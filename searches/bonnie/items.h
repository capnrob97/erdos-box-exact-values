/* items.h  —  F(a,b,c) primitives: Item, grid_rects, build_items, ub table, bounds.
 *  Each "item" = one unique rect-set (set of 2x2 rectangles) with its max cell count.
 *  Items sorted by cells descending (largest first).
 *  RSet has three 64-bit words (up to 192 rectangles).
 *  < 130 lines */
#ifndef ITEMS_H
#define ITEMS_H
#include <cstdio>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cstring>
typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;

static int A, B, C, Nrp, Ncp, Nr;
static int rpid[10][10], cpid[10][10];

struct RSet {
    u64 lo, mid, hi;
    RSet() : lo(0), mid(0), hi(0) {}
    RSet(u64 a, u64 b, u64 c) : lo(a), mid(b), hi(c) {}
    int npop() const { return __builtin_popcountll(lo) + __builtin_popcountll(mid) + __builtin_popcountll(hi); }
};
static inline bool rs_dis(const RSet &a, const RSet &b) {
    return !(a.lo & b.lo) && !(a.mid & b.mid) && !(a.hi & b.hi);
}

static void init_pairs(void) {
    int n = 0;
    for (int i = 0; i < A; ++i) for (int j = i + 1; j < A; ++j) rpid[i][j] = n++;
    Nrp = n; n = 0;
    for (int i = 0; i < B; ++i) for (int j = i + 1; j < B; ++j) cpid[i][j] = n++;
    Ncp = n; Nr = Nrp * Ncp;
}

static RSet rbit(int r1, int r2, int c1, int c2) {
    int id = rpid[r1][r2] * Ncp + cpid[c1][c2];
    if (id < 64) return RSet(u64(1) << id, 0, 0);
    if (id < 128) return RSet(0, u64(1) << (id - 64), 0);
    return RSet(0, 0, u64(1) << (id - 128));
}

static RSet grid_rects(u32 g) {
    RSet res;
    for (int i1 = 0; i1 < A; ++i1) for (int i2 = i1 + 1; i2 < A; ++i2)
        for (int j1 = 0; j1 < B; ++j1) for (int j2 = j1 + 1; j2 < B; ++j2)
            if ((g >> (i1 * B + j1)) & 1 && (g >> (i1 * B + j2)) & 1 &&
                (g >> (i2 * B + j1)) & 1 && (g >> (i2 * B + j2)) & 1) {
                RSet b = rbit(i1, i2, j1, j2);
                res.lo |= b.lo; res.mid |= b.mid; res.hi |= b.hi;
            }
    return res;
}

struct Item { int cells; RSet rects; u32 ex; };
static std::vector<Item> items;

/*
 * With min_cells = N - f(c-1): the search for question (c,N) stays complete
 * because the first layer contributes at most c layers' worth of cells.
 * Remaining c-1 layers contribute at most f(c-1) cells total, so the first
 * layer must have at least N - f(c-1) cells for the sum to reach N.
 * Items with fewer cells than this can never be a valid first layer.
 */
static void build_items(int min_cells = 0) {
    int threshold = (min_cells > 0) ? min_cells : 1;
    /* Two-pass: count qualifying first, reserve exactly that many */
    int qual = 0;
    for (u32 g = 0; g < u32(1) << (A * B); ++g) {
        int cells = __builtin_popcount(g);
        if (cells < threshold) continue;
        qual++;
    }
    struct E { u64 lo, mid, hi; int cells; u32 ex; };
    std::vector<E> v; v.reserve(qual);
    for (u32 g = 0; g < u32(1) << (A * B); ++g) {
        int cells = __builtin_popcount(g);
        if (cells < threshold) continue;
        RSet r = grid_rects(g);
        v.push_back({r.lo, r.mid, r.hi, cells, g});
    }
    std::sort(v.begin(), v.end(), [](const E &a, const E &b) {
        if (a.lo != b.lo) return a.lo < b.lo;
        if (a.mid != b.mid) return a.mid < b.mid;
        if (a.hi != b.hi) return a.hi < b.hi;
        return a.cells > b.cells;
    });
    for (auto &e : v)
        if (items.empty() || e.lo != items.back().rects.lo ||
            e.mid != items.back().rects.mid || e.hi != items.back().rects.hi)
            items.push_back({e.cells, RSet(e.lo, e.mid, e.hi), e.ex});
    std::sort(items.begin(), items.end(), [](const Item &a, const Item &b) {
        if (a.cells != b.cells) return a.cells > b.cells;
        if (a.rects.npop() != b.rects.npop()) return a.rects.npop() < b.rects.npop();
        if (a.rects.lo != b.rects.lo) return a.rects.lo < b.rects.lo;
        if (a.rects.mid != b.rects.mid) return a.rects.mid < b.rects.mid;
        return a.rects.hi < b.rects.hi;
    });
    fprintf(stderr, "  %zu items (min_cells=%d) max-cells=%d\n", items.size(), threshold, items[0].cells);
}

/* UB table: best achievable cells given rect budget + layer count */
static int ub_tbl[200][15], f_small[15];

static void build_ub(void) {
    std::memset(ub_tbl, 0, sizeof(ub_tbl));
    std::vector<int> mx(Nr + 1, 0);
    for (auto &it : items) mx[it.rects.npop()] = std::max(mx[it.rects.npop()], it.cells);
    for (int r = 1; r <= Nr; ++r) mx[r] = std::max(mx[r], mx[r - 1]);
    for (int b = 0; b <= Nr; ++b) {
        ub_tbl[b][0] = 0;
        for (int l = 1; l <= C; ++l) {
            ub_tbl[b][l] = b > 0 ? ub_tbl[b - 1][l] : 0;
            for (int r = 0; r <= b; ++r) {
                int v = mx[r] + ub_tbl[b - r][l - 1];
                if (v > ub_tbl[b][l]) ub_tbl[b][l] = v;
            }
        }
    }
}

static inline int get_ub(int b, int l) {
    if (l <= 0) return 0; if (b < 0) b = 0; if (b > Nr) b = Nr;
    return ub_tbl[b][l];
}

/* safe_ub: no circularity — when computing f(k), only use f_small[r] for r < k */
static inline int safe_ub(int rem, int bud, int k) {
    int b = get_ub(bud, rem);
    if (rem < k) b = std::min(b, f_small[rem]);
    return b;
}

static volatile int INCOMPLETE = 0;
static int g_min_cells = 0;  /* >0 means build_items already filtered by min M */
static int TIMEOUT_S = 3600;
static i64 g_node_limit = 0;  /* >0 means stop after this many nodes (test hook) */
static std::chrono::steady_clock::time_point t_start;
void timeout_handler(int) { INCOMPLETE = 1; }

#endif
