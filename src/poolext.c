/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* poolext.c (2026-12-21) -- one-vertex extension of the pools A of a marked set S in a ge7 graph (no regular induced
 * subgraph on >= 7 vertices), A = vertices adjacent to none of S: the graphs A for which the disjoint union S + A is ge7.
 * A d-regular induced subgraph of S + A is one of S plus one of A, so with rS[d] = the largest d-regular induced subset of
 * S (found by brute force), every d-regular induced subset of A has at most 6 - rS[d] vertices.
 * S must contain an induced cycle or be 1-regular with 6 vertices:
 *  (cycle) rS[2] >= 3: an induced cycle of length >= 4 in A would give 2-regular on >= 7. So A is chordal, has a simplicial
 *          vertex, and deleting it leaves a pool: every A on m + 1 vertices is an A on m plus a vertex joined to a clique.
 *          Regular induced subgraphs of a chordal graph are disjoint unions of equal cliques: the test is on c pairwise
 *          non-adjacent K_{d+1}'s, c = floor((6 - rS[d]) / (d + 1)) + 1, one of them through the new vertex.
 *  (3K2)   rS[1] = 6: A has no edge; same test (the new vertex joined to the empty clique or to a clique: edges refused).
 * Usage: poolext K MASK < A_m.g6 > A_{m+1}.g6 (not deduplicated); "poolext K MASK --raw" instead checks each input graph
 * by the definition, on every subset of S + A, and prints the number of inputs failing (|S| + |A| <= 24).
 * Input order m <= 20; an empty line "?" (order 0) starts it. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static void die(const char *m) { fprintf(stderr, "poolext: %s\n", m); exit(1); }
static int K, rS[8], lim[8]; static uint32_t S[8], A[24]; static int n;
static uint32_t cq[20000]; static int nc;
static void cliques(uint32_t cand, uint32_t cur, int need, int rest) {
    (void)rest; if (!need) { if (nc == 20000) die("cliques"); cq[nc++] = cur; return; }
    while (cand) { int v = __builtin_ctz(cand); cand &= cand - 1; cliques(cand & A[v], cur | 1u << v, need - 1, 0); }
}
static uint32_t nbr(uint32_t s) { uint32_t r = s; while (s) { r |= A[__builtin_ctz(s)]; s &= s - 1; } return r; }
/* c pairwise anticomplete K_q inside `free`, in increasing order of least vertex */
static int packed(uint32_t free, int q, int c) {
    if (!c) return 1;
    if (__builtin_popcount(free) < q * c) return 0;
    while (free) {
        int v = __builtin_ctz(free); free &= free - 1;       /* least vertex of the next clique (in free order) is v */
        uint32_t st[8]; uint32_t cu[8]; int d = 0; st[0] = free & A[v]; cu[0] = 1u << v;
        if (q == 1) { if (packed(free & ~A[v], q, c - 1)) return 1; continue; }
        while (d >= 0) {
            if (!st[d]) { d--; continue; }
            int u = __builtin_ctz(st[d]); st[d] &= st[d] - 1; uint32_t c2 = cu[d] | 1u << u;
            if (d + 2 == q) { if (packed(free & ~nbr(c2), q, c - 1)) return 1; continue; }
            st[d + 1] = st[d] & A[u]; cu[d + 1] = c2; d++;
        }
    }
    return 0;
}
static int good(void) {      /* vertex n - 1 new; A without it is a pool */
    int v = n - 1; uint32_t all = (1u << n) - 1;
    for (int d = 0; d <= 6; d++) {
        int q = d + 1, c = lim[d] / q + 1;
        nc = 0; cliques(A[v], 1u << v, q - 1, 0); int m = nc; static uint32_t loc[20000]; memcpy(loc, cq, m * sizeof *cq);
        for (int i = 0; i < m; i++) if (packed(all & ~nbr(loc[i]), q, c - 1)) return 0;
    }
    return 1;
}
static int read6(const char *l) {
    int m = l[0] - 63; if (m < 0 || m > 20) die("order"); memset(A, 0, sizeof A); int b = 0;
    for (int j = 1; j < m; j++) for (int i = 0; i < j; i++, b++) { int x = l[1 + b / 6] - 63; if (x < 0 || x > 63) die("g6"); if (x >> (5 - b % 6) & 1) { A[i] |= 1u << j; A[j] |= 1u << i; } }
    return m;
}
static void put6(void) {
    char o[64]; int p = 0, b = 0, x = 0; o[p++] = 63 + n;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { x = x << 1 | (A[i] >> j & 1); if (++b == 6) { o[p++] = 63 + x; b = x = 0; } }
    if (b) o[p++] = 63 + (x << (6 - b));
    o[p] = 0; puts(o);
}
static int regular(const uint32_t *G, uint32_t s) { int d = -1; for (uint32_t t = s; t; t &= t - 1) { int e = __builtin_popcount(G[__builtin_ctz(t)] & s); if (d < 0) d = e; else if (d != e) return -1; } return d; }
int main(int argc, char **argv) {
    if (argc < 3) die("usage: poolext K MASK [--raw] < graphs");
    K = atoi(argv[1]); unsigned long M = strtoul(argv[2], 0, 10); int raw = argc > 3 && !strcmp(argv[3], "--raw");
    if (K < 1 || K > 6) die("K");
    for (int i = 1, b = 0; i < K; i++) for (int j = 0; j < i; j++, b++) if (M >> b & 1) { S[i] |= 1u << j; S[j] |= 1u << i; }
    for (uint32_t s = 1; s < 1u << K; s++) { int d = regular(S, s); if (d >= 0 && __builtin_popcount(s) > rS[d]) rS[d] = __builtin_popcount(s); }
    for (int d = 0; d < 8; d++) lim[d] = 6 - rS[d];
    if (rS[2] < 3 && rS[1] != 6) die("S must contain an induced cycle or be 3K2");
    char l[256]; long in = 0, out = 0, badg = 0;
    while (fgets(l, sizeof l, stdin)) {
        in++; n = read6(l);
        if (raw) {
            uint32_t G[26] = {0}; int T = n + K; if (T > 24) die("raw: too large"); int bad = 0;
            for (int i = 0; i < n; i++) G[i] = A[i];
            for (int i = 0; i < K; i++) G[n + i] = S[i] << n;
            for (uint32_t s = 1; s < 1u << T && !bad; s++) if (__builtin_popcount(s) >= 7 && regular(G, s) >= 0) bad = 1;
            badg += bad; continue;
        }
        int m = n; n = m + 1; uint32_t all[40000]; int na = 0;
        for (int q = 0; q <= 5; q++) { nc = 0; cliques((1u << m) - 1, 0, q, 0); for (int i = 0; i < nc; i++) { if (na == 40000) die("all"); all[na++] = cq[i]; } }
        for (int i = 0; i < na; i++) {
            for (int j = 0; j < m; j++) A[j] = (A[j] & ~(1u << m)) | ((all[i] >> j & 1) << m);
            A[m] = all[i]; if (good()) { put6(); out++; }
        }
    }
    if (raw) { printf("%ld graphs, %ld fail\n", in, badg); return badg != 0; }
    fprintf(stderr, "in %ld out %ld\n", in, out); return 0;
}
