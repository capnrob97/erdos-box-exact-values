/* main.cpp  —  solver11 with working sample mode
 *  modes:
 *    Normal:    ./solver11 a b c [min M] [f v1 v2 ...]
 *    Class:     ./solver11 a b c class N K1 [K2] [min M] [f v1 v2 ...] [J nthreads]
 *    Count:     ./solver11 a b c count N [min M] [f v1 v2 ...]
 *    Sample:    ./solver11 a b c sample N S J T [min M] [f v1 v2 ...]
 *  < 200 lines */
#include "search.h"
#include <csignal>
#include <cstring>
#include <cstdlib>
#include <thread>
#include <mutex>
#include <unistd.h>
#include <sys/wait.h>

static void compute_f1to_cminus1(int C, int min_cells) {
    f_small[0] = 0;
    f_small[1] = items[0].cells;
    sol[0] = items[0];
    fprintf(stderr, "\n  k=1 f(1)=%d\n", f_small[1]);
    for (int k = 2; k < C; ++k) {
        int ub = k * f_small[k - 1] / (k - 1);
        fprintf(stderr, "  k=%d upper=%d trying...\n", k, ub);
        int found = 0;
        for (int NN = ub; NN >= f_small[k - 1]; --NN) {
            int res = ask(k, NN);
            if (res == 1) {
                int total = 0;
                for (int l = 0; l < k; ++l) total += sol[l].cells;
                f_small[k] = total;
                fprintf(stderr, "  k=%d FOUND f(%d)=%d\n", k, k, total);
                found = 1;
                break;
            } else if (res == -1) {
                fprintf(stdout, "INCOMPLETE\n");
                fprintf(stderr, "  INCOMPLETE k=%d N=%d\n", k, NN);
                exit(0);
            }
        }
        if (!found) {
            fprintf(stderr, "ERROR: no example found for k=%d\n", k);
            exit(1);
        }
    }
}

static void print_class_line(int K, int l0_cells, int l0_rects,
                            i64 nodes, double secs, int res) {
    const char *label = res == 1 ? "YES" : (res == 0 ? "NO" : "INCOMPLETE");
    fprintf(stdout, "%d %d %d %lld %.1f %s\n", K, l0_cells, l0_rects,
            (long long)nodes, secs, label);
    fflush(stdout);
}

int main(int argc, char *argv[]) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s a b c [count N | class N K1 [K2] | sample N S J T] [min M] [f v1 v2 ...] [J threads]\n", argv[0]);
        return 1;
    }

    /* Parse a, b, c */
    sscanf(argv[1], "%d", &A);
    sscanf(argv[2], "%d", &B);
    sscanf(argv[3], "%d", &C);

    /* Parse all remaining args: keywords and positional values */
    char mode_name[20] = "";
    int opt_N = 0, opt_K1 = 0, opt_K2 = -1;
    int opt_min = 0;
    int f_given = 0;
    int opt_J = 1;
    int opt_S = 0, opt_T = 0;
    std::vector<int> positional;

    int argi = 4;
    while (argi < argc) {
        if (strcmp(argv[argi], "count") == 0) {
            if (strlen(mode_name) > 0) { fprintf(stderr, "ERROR: duplicate mode\n"); return 1; }
            strcpy(mode_name, "count");
            argi++;
        } else if (strcmp(argv[argi], "class") == 0) {
            if (strlen(mode_name) > 0) { fprintf(stderr, "ERROR: duplicate mode\n"); return 1; }
            strcpy(mode_name, "class");
            argi++;
        } else if (strcmp(argv[argi], "sample") == 0) {
            if (strlen(mode_name) > 0) { fprintf(stderr, "ERROR: duplicate mode\n"); return 1; }
            strcpy(mode_name, "sample");
            argi++;
        } else if (strcmp(argv[argi], "min") == 0) {
            argi++;
            if (argi >= argc) { fprintf(stderr, "ERROR: min needs value\n"); return 1; }
            sscanf(argv[argi], "%d", &opt_min);
            argi++;
        } else if (strcmp(argv[argi], "f") == 0) {
            f_given = 1;
            argi++;
            for (int k = 1; k < C && argi < argc; ++k, ++argi)
                sscanf(argv[argi], "%d", &f_small[k]);
        } else if (strcmp(argv[argi], "J") == 0) {
            argi++;
            if (argi >= argc) { fprintf(stderr, "ERROR: J needs value\n"); return 1; }
            sscanf(argv[argi], "%d", &opt_J);
            argi++;
        } else {
            /* Positional number — validate it's actually a number */
            int val;
            char *end;
            val = strtol(argv[argi], &end, 10);
            if (*end != '\0') {
                fprintf(stderr, "ERROR: unrecognized argument '%s'\n", argv[argi]);
                return 1;
            }
            positional.push_back(val);
            argi++;
        }
    }

    /* Assign positional args based on mode */
    int pi = 0;
    if (strlen(mode_name) == 0) {
        /* Normal mode — no positionals expected */
        if (pi < (int)positional.size()) { fprintf(stderr, "ERROR: unexpected positional arg\n"); return 1; }
    } else if (strcmp(mode_name, "count") == 0) {
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: count needs N\n"); return 1; }
        opt_N = positional[pi++];
        if (pi < (int)positional.size()) { fprintf(stderr, "ERROR: extra positional arg\n"); return 1; }
    } else if (strcmp(mode_name, "class") == 0) {
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: class needs N\n"); return 1; }
        opt_N = positional[pi++];
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: class needs K1\n"); return 1; }
        opt_K1 = positional[pi++];
        if (pi < (int)positional.size()) {
            opt_K2 = positional[pi++];
        } else {
            opt_K2 = opt_K1;
        }
    } else if (strcmp(mode_name, "sample") == 0) {
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: sample needs N\n"); return 1; }
        opt_N = positional[pi++];
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: sample needs S\n"); return 1; }
        opt_S = positional[pi++];
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: sample needs J\n"); return 1; }
        opt_J = positional[pi++];
        if (pi >= (int)positional.size()) { fprintf(stderr, "ERROR: sample needs T\n"); return 1; }
        opt_T = positional[pi++];
    }
    if (pi < (int)positional.size()) {
        fprintf(stderr, "ERROR: extra positional arg\n");
        return 1;
    }

    /* Validate sample args */
    if (strcmp(mode_name, "sample") == 0) {
        if (opt_S < 1) { fprintf(stderr, "ERROR: S >= 1\n"); return 1; }
        if (opt_J < 1) { fprintf(stderr, "ERROR: J >= 1\n"); return 1; }
        /* T validation: T>0 = time limit, T=0 = no limit, T<0 = node limit (test) */
    }

    /* Validate min/f consistency */
    bool has_min = (opt_min > 0);
    if (has_min != f_given) {
        fprintf(stderr, "ERROR: min and f must both be given or neither given\n");
        return 1;
    }
    if (has_min && opt_N > 0) {
        int expected_min = opt_N - f_small[C - 1];
        if (opt_min != expected_min) {
            fprintf(stderr, "ERROR: M=%d but N-f(c-1)=%d\n", opt_min, expected_min);
            return 1;
        }
    }

    /* Print mode info to stderr */
    const char *mname = strlen(mode_name) > 0 ? mode_name : "normal";
    fprintf(stderr, "\n=== Mode: %s, a=%d b=%d c=%d, min=%d, J=%d ===\n",
            mname, A, B, C, opt_min, opt_J);
    if (f_given) {
        fprintf(stderr, "  f values:");
        for (int k = 1; k < C; ++k) fprintf(stderr, " %d", f_small[k]);
        fprintf(stderr, "\n");
    }

    /* Initialize */
    init_pairs();
    g_min_cells = opt_min;
    build_items(opt_min);

    fprintf(stderr, "  items stored: %zu\n", items.size());

    build_ub();
    gen_perms(A, rperms);
    gen_perms(B, cperms);
    sym_mark_l0(opt_N > 0 ? opt_N : 0, C, opt_J);

    /* Compute f(1)..f(C-1) — skip if given */
    if (!f_given) {
        compute_f1to_cminus1(C, opt_min);
    } else {
        f_small[0] = 0;
    }

    /* === Count mode === */
    if (strcmp(mode_name, "count") == 0) {
        fprintf(stderr, "  count representatives for ask(%d,%d)...\n", C, opt_N);
        int n = count_reps(C, opt_N);
        fprintf(stdout, "%d\n", n);
        return 0;
    }

    /* === Class mode === */
    if (strcmp(mode_name, "class") == 0) {
        int target_N = opt_N;
        int K1 = opt_K1;
        int K2 = opt_K2;

        /* Filter: items with cells >= opt_min for layer 0 */
        int mc = opt_min;
        if (!mc) mc = target_N - f_small[C - 1];

        /* Collect rep indices with cells >= mc */
        std::vector<int> reps;
        for (int i = 0; i < (int)items.size(); ++i)
            if (do_l0[i] && items[i].cells >= mc)
                reps.push_back(i);
        int nreps = (int)reps.size();
        fprintf(stderr, "  class mode: %d representatives\n", nreps);

        t_start = std::chrono::steady_clock::now();
        signal(SIGALRM, timeout_handler);
        for (int K = K1; K <= K2; ++K) {
            if (K < 0 || K >= nreps) {
                print_class_line(K, 0, 0, 0, 0.0, 0);
                continue;
            }
            fprintf(stderr, "\n  class mode: ask(%d,%d) rep %d\n", C, target_N, K);
            t_start = std::chrono::steady_clock::now();
            int fix = reps[K];
            const Item &fitem = items[fix];
            sol[0] = fitem;
            int res = ask_one_class(C, target_N, fix);
            double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
            print_class_line(K, sol[0].cells, sol[0].rects.npop(), nodes, secs, res);
        }
        return 0;
    }

    /* === Sample mode === */
    if (strcmp(mode_name, "sample") == 0) {
        int S = opt_S;
        int T_sec = opt_T;
        /* Collect rep indices */
        int mc = opt_min;
        if (!mc) mc = opt_N - f_small[C - 1];
        std::vector<int> reps;
        for (int i = 0; i < (int)items.size(); ++i)
            if (do_l0[i] && items[i].cells >= mc)
                reps.push_back(i);
        /* chosen: pair of (rep_index, item_index) so K is the full-list index */
        struct Entry { int rep_idx; int item_idx; };
        std::vector<Entry> chosen;
        if ((int)reps.size() <= S) {
            for (int r = 0; r < (int)reps.size(); ++r)
                chosen.push_back({r, reps[r]});
        } else {
            double step = (double)reps.size() / S;
            for (int s = 0; s < S; ++s) {
                int idx = (int)(s * step + 0.5);
                if (idx >= (int)reps.size()) idx = reps.size() - 1;
                chosen.push_back({idx, reps[idx]});
            }
        }
        fprintf(stderr, "  sample: %d/%d classes chosen\n", (int)chosen.size(), (int)reps.size());
        /* Fork J children */
        int J_eff = opt_J;
        if (J_eff > (int)chosen.size()) J_eff = (int)chosen.size();
        std::vector<pid_t> pids;
        pids.reserve(J_eff);
        for (int j = 0; j < J_eff; ++j) {
            pid_t pid = fork();
            if (pid < 0) { perror("fork"); break; }
            if (pid == 0) {
                /* Child: each class gets its own timer */
                signal(SIGALRM, timeout_handler);
                /* Negative T means node limit for testing */
                i64 class_node_limit = 0;
                if (T_sec < 0) { class_node_limit = -(i64)T_sec; T_sec = 3600; }
                for (int j2 = j; j2 < (int)chosen.size(); j2 += J_eff) {
                    /* Reset per-class state */
                    int K = chosen[j2].rep_idx;   /* class number in full list */
                    int fix = chosen[j2].item_idx;
                    const Item &fitem = items[fix];
                    sol[0] = fitem;
                    /* Set per-class limits */
                    TIMEOUT_S = T_sec;
                    g_node_limit = class_node_limit;
                    int res = ask_one_class(C, opt_N, fix);
                    double secs = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t_start).count();
                    print_class_line(K, sol[0].cells, sol[0].rects.npop(),
                                    nodes, secs, res);
                }
                _exit(0);
            }
            pids.push_back(pid);
        }
        /* Parent: wait for children */
        for (auto &p : pids) {
            int st; waitpid(p, &st, 0);
        }
        return 0;
    }

    /* === Normal mode: compute F(a,b,c) === */
    if (opt_min > 0) {
        f_small[C] = opt_min;
        int ub = C * f_small[C - 1] / (C - 1);
        fprintf(stderr, "  k=%d upper=%d trying...\n", C, ub);
        int found = 0;
        for (int NN = ub + 1; NN >= opt_min; --NN) {
            int res = ask(C, NN);
            if (res == 1) {
                int total = 0;
                for (int l = 0; l < C; ++l) total += sol[l].cells;
                f_small[C] = total;
                fprintf(stderr, "  k=%d FOUND f(%d)=%d\n", C, C, total);
                found = 1;
                break;
            } else if (res == -1) {
                fprintf(stdout, "INCOMPLETE\n");
                fprintf(stderr, "  INCOMPLETE k=%d N=%d\n", C, NN);
                return 0;
            }
        }
        if (!found) {
            fprintf(stderr, "ERROR: no example found for k=%d\n", C);
            return 1;
        }
    } else {
        f_small[C] = f_small[C - 1];
        int ub = C * f_small[C - 1] / (C - 1);
        fprintf(stderr, "  k=%d upper=%d trying...\n", C, ub);
        int found = 0;
        for (int NN = ub; NN >= f_small[C - 1]; --NN) {
            int res = ask(C, NN);
            if (res == 1) {
                int total = 0;
                for (int l = 0; l < C; ++l) total += sol[l].cells;
                f_small[C] = total;
                fprintf(stderr, "  k=%d FOUND f(%d)=%d\n", C, C, total);
                found = 1;
                break;
            } else if (res == -1) {
                fprintf(stdout, "INCOMPLETE\n");
                fprintf(stderr, "  INCOMPLETE k=%d N=%d\n", C, NN);
                return 0;
            }
        }
        if (!found) {
            fprintf(stderr, "ERROR: no example found for k=%d\n", C);
            return 1;
        }
    }

    int total = 0;
    for (int l = 0; l < C; ++l) total += sol[l].cells;
    fprintf(stdout, "F(%d,%d,%d) = %d\n", A, B, C, total);

    for (int l = 0; l < C; ++l) {
        u32 g = sol[l].ex;
        fprintf(stdout, "GRID %d\n", l);
        for (int i = 0; i < A; ++i) {
            for (int j = 0; j < B; ++j)
                fprintf(stdout, "%c", (g >> (i * B + j)) & 1 ? 'X' : '.');
            fprintf(stdout, "\n");
        }
    }

    return 0;
}