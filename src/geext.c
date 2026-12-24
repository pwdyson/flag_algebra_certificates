/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* geext.c -- one-vertex extension of the pools A of a marked set S in a graph with no K5 and no regular induced subgraph
 * on >= 6 vertices (family ge656): A = the vertices adjacent to none of S, i.e. the graphs A for which the disjoint
 * union S + A is in the family. (poolext.c does the same for family ge7.)
 * A d-regular induced subset of S + A is one of S plus one of A, so with rS[d] = the largest d-regular induced subset
 * of S (0 if none), every d-regular induced subset of A has <= 5 - rS[d] vertices; and A has no K5. The family is
 * hereditary, so every A on m + 1 vertices is an A on m vertices plus a vertex with some neighbourhood: all 2^m
 * neighbourhoods are tried, testing every subset through the new vertex.
 * Usage: geext K MASK < A_m.g6 > A_{m+1}.g6 (not deduplicated: pipe through labelg | sort -u); "?" starts it. m <= 15.
 *        geext K MASK --raw < A.g6   checks each input graph from the definition instead, on every subset of S + A, and
 *        prints the number of inputs failing (|S| + |A| <= 24); exit 1 if any fails.
 * Build: cc -std=c11 -O2 -Wall -o geext geext.c */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static void die(const char *m) { fprintf(stderr, "geext: %s\n", m); exit(1); }
/* degree of the regular graph induced by s, or -1 */
static int reg(const uint32_t *G, uint32_t s) {
    int d = -1;
    for (uint32_t t = s; t; t &= t - 1) { int e = __builtin_popcount(G[__builtin_ctz(t)] & s); if (d < 0) d = e; else if (e != d) return -1; }
    return d;
}
int main(int argc, char **argv) {
    int raw = argc == 4 && !strcmp(argv[3], "--raw");
    if (argc != 3 && !raw) die("usage: geext K MASK [--raw] < graphs");
    int K = atoi(argv[1]); unsigned long M = strtoul(argv[2], 0, 10); uint32_t S[6] = {0}; int rS[16] = {0};
    if (K < 1 || K > 6) die("K");
    for (int i = 1, b = 0; i < K; i++) for (int j = 0; j < i; j++, b++) if (M >> b & 1) { S[i] |= 1u << j; S[j] |= 1u << i; }
    for (uint32_t s = 1; s < 1u << K; s++) { int d = reg(S, s), c = __builtin_popcount(s); if (d >= 0 && c > rS[d]) rS[d] = c; }
    char l[64]; static uint32_t can[1 << 15], fo[1 << 15]; long in = 0, badg = 0;
    while (fgets(l, sizeof l, stdin)) {
        int m = l[0] - 63, b = 0; uint32_t A[17] = {0};
        if (m < 0 || m > 15) die("order");
        for (int j = 1; j < m; j++) for (int i = 0; i < j; i++, b++) if ((l[1 + b / 6] - 63) >> (5 - b % 6) & 1) { A[i] |= 1u << j; A[j] |= 1u << i; }
        in++;
        if (raw) {
            uint32_t G[24] = {0}; int T = m + K, bad = 0;
            for (int i = 0; i < m; i++) G[i] = A[i];
            for (int i = 0; i < K; i++) G[m + i] = S[i] << m;
            for (uint32_t s = 1; s < 1u << T && !bad; s++) {
                int c = __builtin_popcount(s); if (c < 5) continue;
                int d = reg(G, s); if ((c >= 6 && d >= 0) || (c == 5 && d == 4)) bad = 1;
            }
            badg += bad; continue;
        }
        /* subsets s of the old vertices that would be bad with the new vertex x of degree d: |s| + 1 > 5 - rS[d] (or a K4
           and d = 4), degrees d - 1 inside N(x) and d outside: then N(x) n s is forced, so store (s, forced part) */
        int nc = 0;
        for (uint32_t s = 0; s < 1u << m; s++) {
            int c = __builtin_popcount(s), mn = 99, mx = 0;
            for (uint32_t t = s; t; t &= t - 1) { int e = __builtin_popcount(A[__builtin_ctz(t)] & s); if (e < mn) mn = e; if (e > mx) mx = e; }
            if (s && mx - mn > 1) continue;
            for (int d = (s ? mx : 0); d <= (s ? mn + 1 : 0); d++) {      /* degrees in {d - 1, d} */
                uint32_t f = 0;
                for (uint32_t t = s; t; t &= t - 1) { int v = __builtin_ctz(t); if (__builtin_popcount(A[v] & s) == d - 1) f |= 1u << v; }
                if (__builtin_popcount(f) != d) continue;
                if (c + 1 > 5 - rS[d] || (d == 4 && c == 4)) { if (nc == 1 << 15) die("list"); can[nc] = s; fo[nc++] = f; }
            }
        }
        for (uint32_t N = 0; N < 1u << m; N++) {
            int ok = 1; for (int i = 0; i < nc && ok; i++) if ((N & can[i]) == fo[i]) ok = 0;
            if (!ok) continue;
            char o[64]; int p = 0, q = 0, x = 0; o[p++] = 63 + m + 1;
            for (int j = 1; j <= m; j++) for (int i = 0; i < j; i++) { int e = j < m ? A[i] >> j & 1 : N >> i & 1; x = x << 1 | e; if (++q == 6) { o[p++] = 63 + x; q = x = 0; } }
            if (q) o[p++] = 63 + (x << (6 - q));
            o[p] = 0; puts(o);
        }
    }
    if (raw) { printf("%ld graphs, %ld fail\n", in, badg); return badg != 0; }
    return 0;
}
