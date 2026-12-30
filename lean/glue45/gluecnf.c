/* gluecnf.c -- one gluing case as a CNF (stdout), and a file TAGS that says what each variable and clause is, for the Lean proof.
   Graph on d + e + 1 vertices: A on 0..d-1, B on d..d+e-1, the last vertex joined to all of A and to nothing in B. The pairs inside A and inside the given part of B are fixed, all others are variables.
   Clauses: forbidden sets (four mutually adjacent, five independent, regular on 6..MAXS vertices) with at most MAXU free pairs, and no vertex of degree above HI (LO must be 0 or 1).
   usage: gluecnf MAXS MAXU LO HI A B TAGS [a:b:bit ...] > cnf      A: graph6; B: "k+graph6", k further vertices that are free; a:b:bit: further fixed pairs (1 edge, 0 no edge).
   TAGS: "v k a b": variable k is the pair a < b; "e a b" / "n a b": fixed edge / non-edge; then one line per clause, in order: "s m v1..vm bits": forbidden pattern on m vertices (pairs in graph6 order);
   "d v u1..uk": v may not have all these neighbours. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int n, var[20][20], nv; static uint32_t adj[20]; static char *buf; static size_t bl, bc; static long nc;
static void rd(const char *s, int o) { int m = s[0] - 63, k = 0; for (int j = 1; j < m; j++) for (int i = 0; i < j; i++, k++) if ((s[1 + k / 6] - 63) >> (5 - k % 6) & 1) adj[o + i] |= 1u << (o + j), adj[o + j] |= 1u << (o + i); }
static void put(int x) { if (bl + 16 > bc) buf = realloc(buf, bc = 2 * bc + 4096); bl += sprintf(buf + bl, "%d ", x); }
static int V[8], m, D, fi[28], fj[28], nf, deg[20], left_[20];
static FILE *tg; static void tag(uint32_t x) { fprintf(tg, "s %d", m); for (int i = 0; i < m; i++) fprintf(tg, " %d", V[i]); fputc(0x20, tg); for (int j = 1; j < m; j++) for (int i = 0; i < j; i++) { int b = adj[V[i]] >> V[j] & 1; for (int k = 0; k < nf; k++) if (fi[k] == V[i] && fj[k] == V[j]) b = x >> k & 1; fputc(0x30 + b, tg); } fputc(10, tg); }
static void rec(int k, uint32_t x) { if (k == nf) { tag(x); for (int a = 0; a < nf; a++) put(x >> a & 1 ? -var[fi[a]][fj[a]] : var[fi[a]][fj[a]]); put(0); buf[bl - 1] = '\n'; nc++; return; }
  int i = fi[k], j = fj[k]; left_[i]--; left_[j]--; for (int b = 0; b < 2; b++) { deg[i] += b; deg[j] += b; if (deg[i] <= D && deg[j] <= D && deg[i] + left_[i] >= D && deg[j] + left_[j] >= D) rec(k + 1, x | (uint32_t)b << k); deg[i] -= b; deg[j] -= b; } left_[i]++; left_[j]++; }
static int fx[20]; /* fx[i]: i is in the fixed part of its side */
static int side(const char *s, int o) { if (*s == 0x2a) return atoi(s + 1); const char *p = strchr(s, 0x2b); int k = p ? atoi(s) : 0; if (p) s = p + 1; int m = s[0] - 63; rd(s, o); for (int i = 0; i < m; i++) fx[o + i] = 1; return m + k; }
int main(int c, char **a) { int MS = atoi(a[1]), MU = atoi(a[2]), LO = atoi(a[3]), HI = atoi(a[4]); int d = side(a[5], 0), e = side(a[6], d); n = d + e + 1; 
  for (int i = 0; i < d; i++) adj[i] |= 1u << (n - 1), adj[n - 1] |= 1u << i;
  for (int i = 0; i < d + e; i++) for (int j = i + 1; j < d + e; j++) if ((i < d) != (j < d) || !fx[i] || !fx[j]) var[i][j] = var[j][i] = ++nv;
  for (int t = 8; t < c; t++) { int x, y, b; if (sscanf(a[t], "%d:%d:%d", &x, &y, &b) != 3 || x >= y || y >= n || !var[x][y]) return 2; var[x][y] = var[y][x] = 0; if (b) adj[x] |= 1u << y, adj[y] |= 1u << x; }
  nv = 0; for (int i = 0; i < d + e; i++) for (int j = i + 1; j < d + e; j++) if (var[i][j]) var[i][j] = var[j][i] = ++nv;
  if (LO > 1) return 1;
  tg = fopen(a[7], "w"); if (!tg) return 1; for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { if (var[i][j]) fprintf(tg, "v %d %d %d\n", var[i][j], i, j); else fprintf(tg, "%c %d %d\n", adj[i] >> j & 1 ? 0x65 : 0x6e, i, j); }
  for (uint32_t s = 1; s < 1u << n; s++) { m = __builtin_popcount(s); if (m < 4 || m > MS) continue; int k = 0; for (uint32_t t = s; t; t &= t - 1) V[k++] = __builtin_ctz(t); nf = 0; for (int i = 0; i < m; i++) deg[V[i]] = left_[V[i]] = 0;
    for (int i = 0; i < m; i++) for (int j = i + 1; j < m; j++) { int p = V[i], q = V[j]; if (var[p][q]) fi[nf] = p, fj[nf++] = q, left_[p]++, left_[q]++; else if (adj[p] >> q & 1) deg[p]++, deg[q]++; }
    if (!nf || nf > MU) continue;
    for (D = 0; D < m; D++) { if (m == 4 && D != 3) continue; if (m == 5 && D) continue; if (m * D % 2) continue; int ok = 1; for (int i = 0; i < m; i++) ok &= deg[V[i]] <= D && deg[V[i]] + left_[V[i]] >= D; if (ok) rec(0, 0); } }
  for (int v = 0; v < n - 1; v++) { int f[20], u = 0, g = __builtin_popcount(adj[v]); for (int w = 0; w < n; w++) if (var[v][w]) f[u++] = var[v][w];
    for (uint32_t t = 0; t < 1u << u; t++) { int p = __builtin_popcount(t); if (0) { for (int i = 0; i < u; i++) if (t >> i & 1) put(f[i]); put(0); buf[bl - 1] = '\n'; nc++; } if (p == HI - g + 1 && p > 0) { fprintf(tg, "d %d", v); for (int w = 0, i = 0; w < n; w++) { if (var[v][w] ? t >> i & 1 : adj[v] >> w & 1) fprintf(tg, " %d", w); if (var[v][w]) i++; } fputc(10, tg); for (int i = 0; i < u; i++) if (t >> i & 1) put(-f[i]); put(0); buf[bl - 1] = '\n'; nc++; } } }
  printf("p cnf %d %ld\n", nv, nc); fwrite(buf, 1, bl, stdout); return 0; }
