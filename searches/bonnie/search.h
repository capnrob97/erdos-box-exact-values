/* search.h  —  ask(k, target): DFS to find k-layer block with total >= target cells.
 *  Returns 1 = found, 0 = search complete none found, -1 = timeout.
 *  On success: sol[0..k-1] holds the example.
 *  Non-increasing cell count constraint. Layer 0 uses only orbit reps (do_l0).
 *  For each call, the first-layer list uses only items with cells >= target - f(k-1)
 *  (remaining k-1 layers contribute at most f(k-1), so fewer would never reach target).
 *  Dynamic vectors — no fixed limit, nothing silently cut off.
 *  When g_min_cells > 0, build_items already pre-filtered, so no extra filtering here.
 *
 *  ask_one_class(k, target, fix_item): one-class mode.
 *    fix_item is the item index to fix as layer 0.
 *    Builds filt[0] from items with cells >= min_cells.
 *    Finds fix_item in filt[0], then builds filt[1] from there.
 *    Then runs normal DFS for layers 1..k-1 (any item, not just reps).
 *    Returns 1/0/-1 same as ask. Sets sol[0..k-1].
 *
 *  count_reps(k, target): returns number of representatives in filt[0] for this ask.
 */
#ifndef SEARCH_H
#define SEARCH_H
#include "sym.h"
#include <csignal>
#include <vector>

static Item sol[15];
static i64 nodes;
static int found_target;
static int g_target;
static std::vector<int> filt[15];

static void dfs(int lyr, int k, int cells, u64 ul, u64 um, u64 uh) {
    nodes++;
    if (g_node_limit > 0 && nodes >= g_node_limit) { INCOMPLETE = 1; return; }
    if (nodes % 5000000 == 0) {
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (dt > TIMEOUT_S) { INCOMPLETE = 1; return; }
    }
    if (lyr == k) {
        if (cells >= g_target) found_target = 1;
        return;
    }
    int rem = k - lyr;
    int used = (int)(__builtin_popcountll(ul) + __builtin_popcountll(um) + __builtin_popcountll(uh));
    int bud = Nr - used;
    if (cells + safe_ub(rem, bud, k) < g_target) return;
    if (INCOMPLETE || found_target) return;
    const std::vector<int> &fl = filt[lyr];
    for (size_t i = 0; i < fl.size(); ++i) {
        if (INCOMPLETE || found_target) return;
        int ii = fl[i];
        if (lyr == 0 && !do_l0[ii]) continue;
        const Item &it = items[ii];
        int rp = it.rects.npop();
        int nb = bud - rp;
        if (nb < 0) continue;
        if (cells + it.cells + safe_ub(rem - 1, nb, k) < g_target) continue;
        if (cells + it.cells * rem < g_target) break;
        sol[lyr] = it;
        std::vector<int> &nxt = filt[lyr + 1];
        nxt.clear();
        for (size_t j = i; j < fl.size(); ++j) {
            int jj = fl[j];
            const Item &jt = items[jj];
            if (jt.cells > it.cells) continue;
            if (jt.rects.lo & it.rects.lo) continue;
            if (jt.rects.mid & it.rects.mid) continue;
            if (jt.rects.hi & it.rects.hi) continue;
            nxt.push_back(jj);
        }
        dfs(lyr + 1, k, cells + it.cells, ul | it.rects.lo, um | it.rects.mid, uh | it.rects.hi);
    }
}

int ask(int k, int target) {
    INCOMPLETE = 0; nodes = 0; found_target = 0; g_target = target;
    t_start = std::chrono::steady_clock::now();
    signal(SIGALRM, timeout_handler);
    alarm(TIMEOUT_S);

    /* Use g_min_cells if set (pre-filtered items), else compute normally */
    int min_cells = g_min_cells ? g_min_cells : (target - f_small[k - 1]);
    int N = (int)items.size();
    filt[0].clear();
    for (int i = 0; i < N; ++i)
        if (items[i].cells >= min_cells)
            filt[0].push_back(i);
    for (int l = 1; l <= k; ++l) filt[l].clear();

    fprintf(stderr, "  ask(k=%d,N=%d): list=%d, min_cells=%d\n", k, target, (int)filt[0].size(), min_cells);
    fprintf(stderr, "  first items: ");
    for (int c = 0; c < 5 && c < (int)filt[0].size(); ++c)
        fprintf(stderr, "%d ", items[filt[0][c]].cells);
    fprintf(stderr, "\n");

    int ub = safe_ub(k, Nr, k);
    if (ub < target) return 0;
    dfs(0, k, 0, 0, 0, 0);
    alarm(0);

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    fprintf(stderr, "  nodes=%lld, time=%.1fs\n", (long long)nodes, dt);

    if (INCOMPLETE) return -1;
    return found_target ? 1 : 0;
}

/* count_reps: how many orbit representatives appear in filt[0] for ask(k,target) */
int count_reps(int k, int target) {
    int min_cells = g_min_cells ? g_min_cells : (target - f_small[k - 1]);
    int N = (int)items.size();
    filt[0].clear();
    for (int i = 0; i < N; ++i)
        if (items[i].cells >= min_cells)
            filt[0].push_back(i);
    int cnt = 0;
    for (auto ii : filt[0])
        if (do_l0[ii]) cnt++;
    return cnt;
}

/* ask_one_class(k, target, fix_item): fix layer 0 to fix_item, search rest normally */
int ask_one_class(int k, int target, int fix_item) {
    INCOMPLETE = 0; nodes = 0; found_target = 0; g_target = target;
    t_start = std::chrono::steady_clock::now();
    signal(SIGALRM, timeout_handler);
    alarm(TIMEOUT_S);

    int min_cells = g_min_cells ? g_min_cells : (target - f_small[k - 1]);
    int N = (int)items.size();
    filt[0].clear();
    for (int i = 0; i < N; ++i)
        if (items[i].cells >= min_cells)
            filt[0].push_back(i);
    for (int l = 1; l <= k; ++l) filt[l].clear();

    fprintf(stderr, "  ask_one_class(k=%d,N=%d,fix=%d): list=%d, min_cells=%d\n",
            k, target, fix_item, (int)filt[0].size(), min_cells);

    int ub = safe_ub(k, Nr, k);
    if (ub < target) { alarm(0); return 0; }

    /* Find fix_item in filt[0] */
    int fix_pos = -1;
    for (uint32_t pos = 0; pos < filt[0].size(); ++pos) {
        if (filt[0][pos] == fix_item) { fix_pos = pos; break; }
    }

    if (fix_pos < 0) { alarm(0); return 0; }
    const Item &fitem = items[fix_item];
    sol[0] = fitem;

    fprintf(stderr, "  fixed layer 0: filt_pos=%d, item=%d, cells=%d, rects=%d\n",
            fix_pos, fix_item, fitem.cells, fitem.rects.npop());

    /* Build filt[1]: from fix_pos onwards in filt[0], cells <= fitem.cells, disjoint rects */
    filt[1].clear();
    for (uint32_t j = fix_pos; j < filt[0].size(); ++j) {
        int jj = filt[0][j];
        const Item &jt = items[jj];
        if (jt.cells > fitem.cells) continue;
        if (jt.rects.lo & fitem.rects.lo) continue;
        if (jt.rects.mid & fitem.rects.mid) continue;
        if (jt.rects.hi & fitem.rects.hi) continue;
        filt[1].push_back(jj);
    }

    /* DFS from layer 1 — do_l0 check only fires at lyr==0, so all items are fair game */
    dfs(1, k, fitem.cells, fitem.rects.lo, fitem.rects.mid, fitem.rects.hi);
    alarm(0);

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    fprintf(stderr, "  nodes=%lld, time=%.1fs\n", (long long)nodes, dt);

    if (INCOMPLETE) return -1;
    return found_target ? 1 : 0;
}
#endif
