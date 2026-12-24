/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* jenum.c -- one-vertex extension step for the possible common-neighbour graphs J of the Engoy note (p. 3).
 *
 * J (common neighbours of two independent roots in a graph with no regular induced 6-vertex subgraph) has
 * no induced C4 (with the two roots: 4-regular on six), no K5 (with one root: K6) and no regular induced
 * 6-vertex subgraph; with --triple (three independent roots) also no independent triple (K3,3).
 * Reads graph6 graphs of order m that satisfy these exclusions, writes every one-vertex extension (new
 * vertex m, all 2^m neighbourhoods) that still satisfies them: the new vertex must not lie in an induced
 * C4, a K5, a regular six or (--triple) an independent triple. Not canonical: pipe through
 * labelg -q | sort -u. Every exclusion is a forbidden pattern (mc, mnc) on the new neighbourhood x:
 * forbidden iff (x & mc) == mc and (x & mnc) == 0; found by backtracking over the bits of x.
 * Usage: jenum [--triple] < order_m.g6 > order_m+1.raw.g6   (m <= 15)
 * Build: cc -std=c11 -O2 -Wall -o jenum jenum.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int m; static uint32_t adj[16];
typedef struct { uint32_t mc, mnc; } Pat;
static Pat pats[16][40000]; static int npat[16];   /* bucketed by highest bit */
static long nout;

static void addpat(uint32_t mc, uint32_t mnc) {
    uint32_t all = mc | mnc; int hb = 31 - __builtin_clz(all);
    if (npat[hb] >= 40000) { fprintf(stderr, "jenum: too many patterns\n"); exit(1); }
    pats[hb][npat[hb]++] = (Pat){mc, mnc};
}
static void write_g6(uint32_t x) {
    int n = m + 1; char out[64]; int c = 0; out[c++] = 63 + n;
    int bits = n * (n - 1) / 2, cur = 0, nb = 0;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        int e = j == m ? (x >> i & 1) : (adj[j] >> i & 1);
        cur = cur << 1 | e; nb++;
        if (nb == 6) { out[c++] = 63 + cur; cur = 0; nb = 0; }
    }
    if (nb) { cur <<= 6 - nb; out[c++] = 63 + cur; }
    (void)bits; out[c++] = '\n'; fwrite(out, 1, c, stdout); nout++;
}
static void dfs(int i, uint32_t x) {
    if (i == m) { write_g6(x); return; }
    for (int b = 0; b <= 1; b++) {
        uint32_t y = x | (uint32_t)b << i, ok = 1;
        for (int p = 0; p < npat[i] && ok; p++) if ((y & pats[i][p].mc) == pats[i][p].mc && !(y & pats[i][p].mnc)) ok = 0;
        if (ok) dfs(i + 1, y);
    }
}
int main(int argc, char **argv) {
    int triple = argc > 1 && !strcmp(argv[1], "--triple");
    char line[64]; long nin = 0;
    while (fgets(line, sizeof line, stdin)) {
        int n = line[0] - 63; if (n < 0 || n > 15) { fprintf(stderr, "jenum: order must be 0..15\n"); return 1; }
        m = n; memset(adj, 0, sizeof adj); nin++;
        int k = 0;
        for (int j = 1; j < n; j++) for (int i = 0; i < j; i++, k++) {
            int c = line[1 + k / 6] - 63;
            if (c >> (5 - k % 6) & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
        memset(npat, 0, sizeof npat);
        /* induced C4 through the new vertex v: v-a-b-c-v, a,c nonadjacent, b adjacent to both, v not to b */
        for (int a = 0; a < m; a++) for (int c = a + 1; c < m; c++) {
            if (adj[a] >> c & 1) continue;
            uint32_t common = adj[a] & adj[c];
            for (int b = 0; b < m; b++) if (common >> b & 1) addpat(1u << a | 1u << c, 1u << b);
        }
        /* K5 through v: v adjacent to a K4 */
        for (int a = 0; a < m; a++) for (int b = a + 1; b < m; b++) if (adj[a] >> b & 1)
            for (int c = b + 1; c < m; c++) if ((adj[a] & adj[b]) >> c & 1)
                for (int d = c + 1; d < m; d++) if ((adj[a] & adj[b] & adj[c]) >> d & 1) addpat(1u << a | 1u << b | 1u << c | 1u << d, 0);
        /* regular six through v: 5-set S, common degree d; v adjacent exactly to the degree-(d-1) vertices of S */
        for (uint32_t S = 0; S < (1u << m); S++) {
            if (__builtin_popcount(S) != 5) continue;
            for (int d = 0; d <= 5; d++) {
                uint32_t P = 0, Q = 0; int ok = 1;
                for (int u = 0; u < m && ok; u++) if (S >> u & 1) {
                    int du = __builtin_popcount(adj[u] & S);
                    if (du == d - 1) P |= 1u << u; else if (du == d) Q |= 1u << u; else ok = 0;
                }
                if (ok && __builtin_popcount(P) == d) addpat(P, Q);
            }
        }
        /* independent triple through v (--triple): v nonadjacent to an independent pair */
        if (triple) for (int a = 0; a < m; a++) for (int b = a + 1; b < m; b++) if (!(adj[a] >> b & 1)) addpat(0, 1u << a | 1u << b);
        /* patterns with no bits (m = 0 cases) cannot occur: every pattern names at least one old vertex */
        dfs(0, 0);
    }
    fprintf(stderr, "jenum: %ld inputs, %ld raw extensions\n", nin, nout);
    return 0;
}
