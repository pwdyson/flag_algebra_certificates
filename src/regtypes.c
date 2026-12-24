/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* regtypes.c -- regular induced subgraphs of small graphs (graph6, one per line, up to 16 vertices), two modes:
 *
 *   regtypes filter LO HI   writes the input graphs with no regular induced subgraph on m vertices for any
 *                           LO <= m <= HI (the window list of a family: eq6 = 6 6, ge6 = 6 9)
 *   regtypes filter LO HI K also drops the graphs with a clique on K vertices (eq656 = 6 6 5: no K5)
 *   regtypes classify       for each input graph (9 vertices) writes one line
 *                             g6 r7 r8 r9 C7 K3C4 cC7 cK3C4
 *                           r7, r8, r9 = the numbers of regular induced subgraphs on 7, 8, 9 vertices, and the regular
 *                           7-sets by type: C7 / K3C4 = 2-regular (a 7-cycle / a triangle plus a 4-cycle), cC7 / cK3C4
 *                           = 4-regular (their complements). A graph with no regular 6-set has no 7-set of degree 0, 1,
 *                           3, 5 or 6 (odd degrees are impossible on 7 vertices; degree 0 / 6 would contain an
 *                           independent / complete 6-set); such a set is an error. A class {G, complement of G} has the
 *                           same r7, r8, r9 for both members, and C7 + cC7, K3C4 + cK3C4 are the same for both.
 *
 * A set S induces a regular graph when every vertex of S has the same number of neighbours inside S; every subset of
 * the given size is tested. Build: cc -std=c11 -O2 -Wall -o regtypes regtypes.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n;
static unsigned adj[16];

static void die(const char *m) { fprintf(stderr, "regtypes: %s\n", m); exit(1); }

static int parse(const char *s)
{
    if (s[0] < 63 || s[0] > 62 + 16) return 0;
    n = s[0] - 63;
    memset(adj, 0, sizeof adj);
    int bit = 0, len = (int)strlen(s);
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++, bit++) {
            int c = 1 + bit / 6;
            if (c >= len) return 0;
            if (((s[c] - 63) >> (5 - bit % 6)) & 1) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
    return 1;
}

/* degree of the regular graph induced by the vertex set m, or -1 if it is not regular */
static int reg_degree(unsigned m)
{
    int d = -1;
    for (int v = 0; v < n; v++)
        if (m >> v & 1) {
            int dv = __builtin_popcount(adj[v] & m);
            if (d < 0) d = dv; else if (dv != d) return -1;
        }
    return d;
}

/* is the 2-regular graph induced by m (adjacency a) one cycle through all of m? */
static int one_cycle(unsigned m, const unsigned *a)
{
    int v0 = __builtin_ctz(m); unsigned seen = 1u << v0, fr = 1u << v0;
    while (fr) {
        int u = __builtin_ctz(fr); fr &= fr - 1;
        unsigned nb = a[u] & m & ~seen; seen |= nb; fr |= nb;
    }
    return seen == m;
}

int main(int argc, char **argv)
{
    int filter = 0, lo = 0, hi = 0, noclique = 0;
    if ((argc == 4 || argc == 5) && !strcmp(argv[1], "filter")) {
        filter = 1; lo = atoi(argv[2]); hi = atoi(argv[3]);
        if (lo < 1 || hi < lo || hi > 16) die("filter LO HI: need 1 <= LO <= HI <= 16");
        if (argc == 5 && ((noclique = atoi(argv[4])) < 2 || noclique > 16)) die("filter LO HI K: need 2 <= K <= 16");
    } else if (!(argc == 2 && !strcmp(argv[1], "classify")))
        die("usage: regtypes filter LO HI [K] | regtypes classify");
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        if (!parse(line)) die("bad graph6 line");
        unsigned full = (n == 32) ? ~0u : (1u << n) - 1;
        if (filter) {
            int bad = 0;
            for (unsigned m = 1; m <= full && !bad; m++) {
                int c = __builtin_popcount(m);
                if (c >= lo && c <= hi && reg_degree(m) >= 0) bad = 1;
                if (noclique && c == noclique && reg_degree(m) == noclique - 1) bad = 1;
            }
            if (!bad) puts(line);
            continue;
        }
        if (n != 9) die("classify: graphs on 9 vertices only");
        unsigned co[16];
        for (int v = 0; v < n; v++) co[v] = full & ~adj[v] & ~(1u << v);
        long r7 = 0, r8 = 0, r9 = 0, c7 = 0, k3c4 = 0, cc7 = 0, ck3c4 = 0;
        for (unsigned m = 1; m <= full; m++) {
            int c = __builtin_popcount(m);
            if (c < 7) continue;
            int d = reg_degree(m);
            if (d < 0) continue;
            if (c == 8) { r8++; continue; }
            if (c == 9) { r9++; continue; }
            r7++;
            if (d == 2) { if (one_cycle(m, adj)) c7++; else k3c4++; }
            else if (d == 4) { if (one_cycle(m, co)) cc7++; else ck3c4++; }
            else die("classify: a regular 7-set of degree other than 2 or 4 (the graph has a regular 6-set)");
        }
        printf("%s %ld %ld %ld %ld %ld %ld %ld\n", line, r7, r8, r9, c7, k3c4, cc7, ck3c4);
    }
    return 0;
}
