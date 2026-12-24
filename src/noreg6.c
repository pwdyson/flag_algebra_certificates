/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* noreg6.c -- filter for the window list: reads graphs in graph6 format (one per line, up to 16 vertices) and
 * writes those with no regular induced subgraph on exactly six vertices.
 *
 * A 6-set S induces a regular graph when every vertex of S has the same number of neighbours inside S. Every 6-subset
 * of the vertex set is tested (84 subsets on 9 vertices). Used as  geng -q 9 | noreg6  (see scripts/make_windows.sh).
 * Build: cc -std=c11 -O2 -Wall -o noreg6 noreg6.c
 */
#include <stdio.h>
#include <string.h>

static int n;
static unsigned adj[16];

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

static int has_regular6(void)
{
    for (unsigned S = 0; S < (1u << n); S++) {
        if (__builtin_popcount(S) != 6) continue;
        int d = -1, ok = 1;
        for (int v = 0; v < n && ok; v++)
            if (S >> v & 1) {
                int dv = __builtin_popcount(adj[v] & S);
                if (d < 0) d = dv; else if (dv != d) ok = 0;
            }
        if (ok) return 1;
    }
    return 0;
}

int main(void)
{
    char line[256];
    long in = 0, out = 0;
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        if (line[0] == '>' || line[0] == ':' || line[0] == '&') { fprintf(stderr, "noreg6: graph6 only\n"); return 1; }
        if (!parse(line)) { fprintf(stderr, "noreg6: bad graph6 line %ld\n", in + 1); return 1; }
        in++;
        if (!has_regular6()) { puts(line); out++; }
    }
    fprintf(stderr, "noreg6: %ld graphs read, %ld with no regular induced 6-vertex subgraph\n", in, out);
    return 0;
}
