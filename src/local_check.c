/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* local_check.c -- the local inequalities of the Engoy note (p. 3) on a list of possible J graphs.
 *
 * For each graph J (graph6, order 0..15) on stdin: L2 = sum over subsets A of V(J), |A| <= 6, of w2[type(A)]
 * (the empty set counted once); if J has no independent triple also L3 = sum over |A| <= 5 of w3[type(A)].
 * The note needs L2 >= 0 on every J of the pair list and L3 >= 0 on every J of the triple list.
 * Types and pools come from score9.c (included, its main renamed), so they are classified exactly as in
 * the scorer. Prints per order: graphs, min L2, triple-free graphs, min L3; then the overall minima and
 * PASS/FAIL. Usage: local_check cert.txt < J_all.g6
 *
 * One-orientation families (2026-12-20; CG9_FAMILY=eq656 or CG9_ONEORIENT=1, as score9): two pair-type
 * inequalities with their own J lists, both filters of the same input list (the pair list of make_J.sh, which
 * holds every graph with no induced C4, no K5 and no regular induced six):
 *   pool 2  -- J = common neighbours of two non-adjacent vertices of the host: with family eq656 (no K5 in the
 *              host) J has no K4 (K4 + a root = K5), so L2 >= 0 is needed on the K4-free graphs of the list only
 *              (on all of them with CG9_ONEORIENT=1 and an eq6 / ge6 family); the same filter for L3;
 *   pool 2c -- J = common non-neighbours of two adjacent vertices, read in the complement: there J has no
 *              induced C4, no K5 (+ a root: K6, an independent 6-set of the host) and no regular six, and with
 *              family eq656 no independent 5-set (a K5 of the host); so L2c = sum over |A| <= 6 of
 *              wc[type(A)] >= 0 is needed on the I5-free graphs of the list (all of them for CG9_ONEORIENT=1).
 * Build: cc -std=c11 -O2 -Wall -o local_check local_check.c
 */
#define main score9_main
#include "score9.c"
#undef main

static int has_clique(const uint16_t *a, int n, int k, int compl) {   /* a K_k (compl: an independent k-set) */
    int v[16], d = 0; v[0] = -1;
    while (d >= 0) {                                       /* iterative subset search, v increasing */
        v[d]++;
        if (v[d] >= n) { d--; continue; }
        int okv = 1;
        for (int i = 0; i < d && okv; i++) { int e = a[v[d]] >> v[i] & 1; if (compl ? e : !e) okv = 0; }
        if (!okv) continue;
        if (d + 1 == k) return 1;
        d++; v[d] = v[d - 1];
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) die("usage: local_check cert.txt < graphs.g6");
    const char *fam = getenv("CG9_FAMILY"), *one = getenv("CG9_ONEORIENT");
    if (fam && !strcmp(fam, "eq656")) { ONE = 1; FAM_K5 = 1; }
    if (one && !strcmp(one, "1")) ONE = 1;
    read_cert(argv[1]); build_tables();
    char line[64];
    long cnt[17] = {0}, cnt3[17] = {0}, cntc[17] = {0}; i128 min2[17], min3[17], minc[17];
    int have2[17] = {0}, have3[17] = {0}, havec[17] = {0};
    while (fgets(line, sizeof line, stdin)) {
        int n = line[0] - 63; if (n < 0 || n > 15) die("order must be 0..15");
        uint16_t a[16] = {0}; int k = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, k++)
            if ((line[1 + k / 6] - 63) >> (5 - k % 6) & 1) { a[i] |= 1 << j; a[j] |= 1 << i; }
        int indep3 = 0;
        for (int x = 0; x < n; x++) for (int y = x + 1; y < n; y++) for (int z = y + 1; z < n; z++)
            if (!(a[x] >> y & 1) && !(a[x] >> z & 1) && !(a[y] >> z & 1)) indep3 = 1;
        int need2 = !(FAM_K5 && has_clique(a, n, 4, 0)), needc = ONE && !(FAM_K5 && has_clique(a, n, 5, 1));
        i128 L2 = 0, L3 = 0, Lc = 0;
        for (uint32_t S = 0; S < (1u << n); S++) {
            int s = __builtin_popcount(S); if (s > 6) continue;
            int v[6], c = 0; for (int u = 0; u < n; u++) if (S >> u & 1) v[c++] = u;
            int t = ltype[s][mask_of(a, v, s)];
            if (t < 0) die("subset of an unlisted type in a J graph");
            L2 += pool[2][t];
            if (!indep3 && s <= 5) L3 += pool[3][t];
            if (ONE) Lc += poolc2[t];
        }
        if (need2) { cnt[n]++; if (!have2[n] || L2 < min2[n]) min2[n] = L2; have2[n] = 1; }
        if (need2 && !indep3) { cnt3[n]++; if (!have3[n] || L3 < min3[n]) min3[n] = L3; have3[n] = 1; }
        if (needc) { cntc[n]++; if (!havec[n] || Lc < minc[n]) minc[n] = Lc; havec[n] = 1; }
    }
    i128 m2 = 0, m3 = 0, mc = 0; int h2 = 0, h3 = 0, hc = 0; long tot = 0, tot3 = 0, totc = 0;
    for (int n = 0; n <= 16; n++) {
        printf("order %2d: graphs %7ld", n, cnt[n]); if (have2[n]) { printf(", min L2 "); print128(min2[n]); }
        printf("; triple-free %3ld", cnt3[n]); if (have3[n]) { printf(", min L3 "); print128(min3[n]); }
        if (ONE) { printf("; pool 2c graphs %7ld", cntc[n]); if (havec[n]) { printf(", min L2c "); print128(minc[n]); } }
        printf("\n");
        tot += cnt[n]; tot3 += cnt3[n]; totc += cntc[n];
        if (have2[n] && (!h2 || min2[n] < m2)) { m2 = min2[n]; h2 = 1; }
        if (have3[n] && (!h3 || min3[n] < m3)) { m3 = min3[n]; h3 = 1; }
        if (havec[n] && (!hc || minc[n] < mc)) { mc = minc[n]; hc = 1; }
    }
    printf("total graphs %ld, triple-free %ld; min L2 ", tot, tot3); print128(m2); printf(", min L3 "); print128(m3);
    if (ONE) { printf("; pool 2c graphs %ld, min L2c ", totc); print128(mc); }
    int pass = m2 >= 0 && m3 >= 0 && mc >= 0;
    printf("\n%s\n", pass ? "PASS: every local inequality holds" : "FAIL: a local inequality is violated");
    return !pass;
}
