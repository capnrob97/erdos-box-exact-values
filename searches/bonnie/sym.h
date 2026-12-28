/* sym.h  —  symmetry: threaded sym_mark_l0 with ceil(N/c) filter.
 *  grid_rects called once per canonical grid.
 *  do_l0[i]=1  =>  item i may be layer-0 (orbit rep).
 * do_l0[i]=0  =>  skip (symmetric to earlier item).
 *  < 120 lines */
#ifndef SYM_H
#define SYM_H
#include "items.h"
#include <thread>
#include <mutex>
#include <unordered_set>
#include <chrono>

static std::vector<std::vector<int>> rperms, cperms;
static void gen_perms(int n, std::vector<std::vector<int>> &o) {
    std::vector<int> p(n); for (int i = 0; i < n; ++i) p[i] = i;
    o.clear(); do { o.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
}
static inline void perm_grid_rows(u32 g, const std::vector<int> &rr, u32 &out) {
    u32 v = 0;
    for (int r = 0; r < A; ++r) {
        u32 rw = (g >> (rr[r] * B)) & (u32((1 << B) - 1));
        v |= rw << (r * B);
    }
    out = v;
}
static inline u32 grid_col_sorted(u32 g) {
    int cv[10];
    for (int j = 0; j < B; ++j) {
        int v = 0; for (int i = 0; i < A; ++i) v |= ((g >> (i * B + j)) & 1) << i;
        cv[j] = v;
    }
    std::sort(cv, cv + B); std::reverse(cv, cv + B);
    u32 res = 0;
    for (int i = 0; i < A; ++i) for (int j = 0; j < B; ++j)
        if (cv[j] & (1 << i)) res |= u32(1) << (i * B + j);
    return res;
}
static RSet perm_rs(const RSet &src, const std::vector<int> &rr, const std::vector<int> &cc) {
    RSet res;
    for (int r1 = 0; r1 < A; ++r1) for (int r2 = r1 + 1; r2 < A; ++r2)
        for (int c1 = 0; c1 < B; ++c1) for (int c2 = c1 + 1; c2 < B; ++c2) {
            RSet b = rbit(r1, r2, c1, c2);
            if ((b.lo && !(src.lo & b.lo)) || (b.mid && !(src.mid & b.mid)) ||
                (b.hi && !(src.hi & b.hi))) continue;
            int ar = rr[r1] < rr[r2] ? rr[r1] : rr[r2];
            int br = rr[r1] > rr[r2] ? rr[r1] : rr[r2];
            int ac = cc[c1] < cc[c2] ? cc[c1] : cc[c2];
            int bc = cc[c1] > cc[c2] ? cc[c1] : cc[c2];
            RSet nb = rbit(ar, br, ac, bc);
            res.lo |= nb.lo; res.mid |= nb.mid; res.hi |= nb.hi;
        }
    return res;
}

static std::vector<char> do_l0;

static void sym_mark_l0(int N_val, int C_val, int J) {
    int total = (int)items.size();
    do_l0.assign(total, 1); do_l0[0] = 1;

    /* ceil(N/c) filter: items with fewer cells can never be first layer */
    int min_cells_for_l0 = (N_val + C_val - 1) / C_val;

    for (int i = 0; i < total; ++i)
        if (items[i].cells < min_cells_for_l0) do_l0[i] = 0;
    fprintf(stderr, "  ceil(N/c)=%d, items with cells<%d filtered\n",
            min_cells_for_l0, min_cells_for_l0);

    long long sym_work = (long long)rperms.size() * (long long)cperms.size();
    struct Cf { u64 lo, mid, hi; };
    struct CfHash {
        size_t operator()(const Cf &c) const {
            return std::hash<u64>()(c.lo) ^ (std::hash<u64>()(c.mid) << 1) ^ (std::hash<u64>()(c.hi) >> 1);
        }
    };
    struct CfEq {
        bool operator()(const Cf &a, const Cf &b) const {
            return a.lo == b.lo && a.mid == b.mid && a.hi == b.hi;
        }
    };

    auto t0 = std::chrono::steady_clock::now();
    if (sym_work <= 5000) {
        std::vector<Cf> canon(total);
        std::mutex m;
        auto work = [&](int tid) {
            for (int i = tid; i < total; i += J) {
                if (do_l0[i] == 0) continue;
                u64 cLo = items[i].rects.lo, cMid = items[i].rects.mid, cHi = items[i].rects.hi;
                for (auto &rr : rperms) for (auto &cc : cperms) {
                    RSet r = perm_rs(items[i].rects, rr, cc);
                    if (r.lo < cLo || (r.lo == cLo && (r.mid < cMid ||
                        (r.mid == cMid && r.hi < cHi)))) { cLo = r.lo; cMid = r.mid; cHi = r.hi; }
                }
                std::lock_guard<std::mutex> lk(m);
                canon[i] = {cLo, cMid, cHi};
            }
        };
        std::vector<std::thread> threads;
        for (int t = 0; t < J; ++t) threads.emplace_back(work, t);
        for (auto &th : threads) th.join();
        std::unordered_set<Cf, CfHash, CfEq> seen;
        for (int i = 0; i < total; ++i)
            if (!seen.emplace(canon[i]).second) do_l0[i] = 0;
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        fprintf(stderr, "  orbits: %d -> %zu in %.1fs (RSet perm, %d threads)\n",
                total, (size_t)seen.size(), dt, J);
    } else {
        std::vector<Cf> canon(total);
        std::mutex m;
        auto work = [&](int tid) {
            for (int i = tid; i < total; i += J) {
                if (do_l0[i] == 0) continue;
                u32 g = items[i].ex; u32 best_g = g;
                for (auto &rr : rperms) {
                    u32 tmp; perm_grid_rows(g, rr, tmp);
                    tmp = grid_col_sorted(tmp);
                    if (tmp < best_g) best_g = tmp;
                }
                Cf c = {grid_rects(best_g).lo, grid_rects(best_g).mid, grid_rects(best_g).hi};
                std::lock_guard<std::mutex> lk(m);
                canon[i] = c;
            }
        };
        std::vector<std::thread> threads;
        for (int t = 0; t < J; ++t) threads.emplace_back(work, t);
        for (auto &th : threads) th.join();
        std::unordered_set<Cf, CfHash, CfEq> seen;
        for (int i = 0; i < total; ++i)
            if (!seen.emplace(canon[i]).second) do_l0[i] = 0;
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        fprintf(stderr, "  orbits: %d -> %zu in %.1fs (cheap, %d threads)\n",
                total, (size_t)seen.size(), dt, J);
    }
}
#endif
