/* SPDX-FileCopyrightText: 2026-2027 Paul W. Dyson
   SPDX-License-Identifier: GPL-3.0-or-later */
/* score10.c -- exact check of a certificate on 10-vertex graphs for "no regular induced subgraph on exactly 6 vertices" (family closed under complement).
   usage: score10 WINDOWS9.g6 TOTALS9.txt LINKS8.txt PAIR6.txt PART NPARTS [--list]
   WINDOWS9: all admissible 9-vertex graphs up to isomorphism and complement. TOTALS9: "line total" for each, the exact totals of score9 (sum over 9! orders and both orientations; its average over the 9-sets of a host
   is >= 0). LINKS8: first line "host K ntypes C", then for each 8-vertex type "key m" (key: canonical form as in ckey, m = number of admissible patterns) and m lines of K integers, patterns in increasing order.
   For a 10-set T: total(T) = 80640 * (sum of the ten TOTALS9) + C * sum over the 45 pairs {u, v} of (80640 / |A|) * sum over a in A of [ 2 (host - 9) <c_au, c_av> + |c_au|^2 + |c_av|^2 ], c = row of the pattern of
   the vertex on the other 8, A = the maps of the 8-vertex type to itself or to its complement (|A| divides 2 * 8! = 80640). For a fixed 8-set the bracket summed over the pairs outside is (host - 9) |sum c|^2 >= 0.
   So if every total(T) < 0 there is no such graph on host vertices. Every admissible T is an extension of a window by one vertex: all 512 patterns of every window are tried; admissible = no regular induced six
   (tested directly on the sets with the new vertex). Windows number i with i % NPARTS == PART; PART -1: all parts, NPARTS processes sharing the tables, verdict PASS or FAIL. Output: counts, the largest total, the number >= 0; exit 1 if any is >= 0. All sums in 128-bit integers with overflow
   checks. PAIR6 ("-": none): squares on 6 roots + 2 vertices: first line "host K ntypes C6", for each of the 74 non-regular 6-vertex types "key m" and m lines of K integers (columns: unordered pairs of patterns and the bit between, as in load6).
   For a 6-set W and the pairs A outside: |sum of c_A|^2 >= 0, times L = (host - 8)(host - 9), shared out over the 10-sets T: 2 L <c_A, c_B> (A, B disjoint), 2 (host - 8) <c_A, c_B> (one common vertex) and 2 |c_A|^2. The last two
   are added to the totals of the ten 9-sets (a pair A of T is in two of them, so |c_A|^2 once each). total(T) gets 56 C6 times these, with <,> replaced by 1440 x its average over the maps of the type to itself or its complement.
   Labelled count: sum over windows of (number of labellings of its class) x (admissible patterns) = number of labelled admissible 10-vertex graphs. --list: "line pattern total" for each extension (tests). */
#include "nauty.h"
#include "gtools.h"
#include <stdint.h>
#include <sys/wait.h>
#include <unistd.h>
typedef uint64_t u64; typedef __int128 i128; typedef long long ll;
#define DIE(...) do { fprintf(stderr, "score10: "); fprintf(stderr, __VA_ARGS__); fputc(10, stderr); exit(2); } while (0)
static i128 add(i128 a, i128 b) { i128 r; if (__builtin_add_overflow(a, b, &r)) DIE("overflow"); return r; }
static i128 mul(i128 a, i128 b) { i128 r; if (__builtin_mul_overflow(a, b, &r)) DIE("overflow"); return r; }
static char *str(i128 x) { static char b[4][48]; static int k; char *p = b[k = (k + 1) % 4] + 47; int neg = x < 0; unsigned __int128 u = neg ? -(unsigned __int128)x : x; *p = 0; do *--p = 48 + (int)(u % 10); while (u /= 10); if (neg) *--p = '-'; return p; }
static i128 rdi(const char *s) { int neg = *s == '-'; i128 r = 0; if (neg) s++; if (*s < '0' || *s > '9') DIE("number expected: %s", s); while (*s >= '0' && *s <= '9') r = add(mul(r, 10), *s++ - 48); return neg ? -r : r; }
static DEFAULTOPTIONS_GRAPH(opt); static int lab[10], ptn[10], orbs[10]; static statsblk st; static double grp;
static u64 canon(const int *a, int n, int flip, int *lb) { graph g[10], c[10]; opt.getcanon = TRUE; int full = (1 << n) - 1;
  for (int i = 0; i < n; i++) { int r = flip ? full & ~a[i] & ~(1 << i) : a[i]; g[i] = 0; for (int j = 0; j < n; j++) if (r >> j & 1) ADDELEMENT(&g[i], j); }
  densenauty(g, lab, ptn, orbs, &opt, &st, 1, n, c); grp = st.grpsize1; for (int i = 0; i < st.grpsize2; i++) grp *= 10; if (lb) for (int i = 0; i < n; i++) lb[i] = lab[i];
  u64 k = 0; for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) k = k << 1 | (ISELEMENT(&c[i], j) ? 1 : 0); return k; }
static u64 ckey(const int *a, int n, int *lb, int *f, int *self) { int l0[10], l1[10]; u64 x = canon(a, n, 0, l0), y = canon(a, n, 1, l1); int c = y < x; if (f) *f = c; if (self) *self = x == y; if (lb) memcpy(lb, c ? l1 : l0, n * sizeof(int)); return c ? y : x; }
static void unkey(u64 k, int n, int *a) { int e = n * (n - 1) / 2; for (int i = 0; i < n; i++) a[i] = 0; for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) if (k >> --e & 1) a[i] |= 1 << j, a[j] |= 1 << i; }
static int regular(const int *a, int s) { int d = -1; for (int t = s; t; t &= t - 1) { int e = __builtin_popcount(a[__builtin_ctz(t)] & s); if (d < 0) d = e; else if (d != e) return 0; } return 1; }
static int bad6(const int *a, int n) { for (int s = 0; s < 1 << n; s++) if (__builtin_popcount(s) == 6 && regular(a, s)) return 1; return 0; }
#define HS (1 << 20)
typedef struct { u64 *k; int *v; } H; static H mk(void) { H h; h.k = malloc(HS * 8); memset(h.k, 255, HS * 8); h.v = malloc(HS * 4); return h; }
static int *at(H *h, u64 k, int ins) { u64 i = (k * 0x9E3779B97F4A7C15ull) >> 44; while (h->k[i] != ~0ull && h->k[i] != k) i = (i + 1) & (HS - 1); if (h->k[i] == ~0ull) { if (!ins) return 0; h->k[i] = k; h->v[i] = -1; } return &h->v[i]; }
static void del(const int *a, int n, int mask, int *map, int *b) { int m = 0; for (int i = 0; i < n; i++) if (!(mask >> i & 1)) map[m++] = i; for (int i = 0; i < m; i++) { b[i] = 0; for (int j = 0; j < m; j++) if (a[map[i]] >> map[j] & 1) b[i] |= 1 << j; } }
/* ---------- squares on 6 roots + 2 vertices (PAIR6 file) ---------- */
static int P6[720][6], n6p, t6[1 << 15], q6[1 << 15], f6[1 << 15], M6[200], nT6; static int16_t (*c6)[64][64][2]; static ll **G6, C6m;   /* G6: 1440 x the average over the maps of <c_A, c_B>, lower triangle */
static void perm6(int k, int *p, int u) { if (k == 6) { memcpy(P6[n6p++], p, 24); return; } for (int i = 0; i < 6; i++) if (!(u >> i & 1)) { p[k] = i; perm6(k + 1, p, u | 1 << i); } }
static int key6(const int *a, const int *p, int f) { int k = 0; for (int i = 1; i < 6; i++) for (int j = 0; j < i; j++) k = k << 1 | ((a[p[i]] >> p[j] & 1) ^ f); return k; }
static void unkey6(int k, int *a) { int e = 15; memset(a, 0, 24); for (int i = 1; i < 6; i++) for (int j = 0; j < i; j++) if (k >> --e & 1) a[i] |= 1 << j, a[j] |= 1 << i; }
static inline long tri(long i, long j) { return i < j ? j * (j + 1) / 2 + i : i * (i + 1) / 2 + j; }
static void load6(const char *fn, int host) { int a[10], p[6], h, K; perm6(0, p, 0); FILE *f = fopen(fn, "r"); if (!f || fscanf(f, "%d %d %d %lld", &h, &K, &nT6, &C6m) != 4 || h != host || K < 1 || K > 4096 || nT6 < 1 || nT6 > 199 || C6m < 1) DIE("pair6 file");
  static int T[200]; int n = 0; for (int g = 0; g < 1 << 15; g++) { unkey6(g, a); t6[g] = -1; if (regular(a, 63)) continue; int b = 1 << 15; for (int q = 0; q < 720; q++) for (int z = 0; z < 2; z++) { int k = key6(a, P6[q], z); if (k < b) b = k, q6[g] = q, f6[g] = z; } if (b == g) { if (n >= 199) DIE("types"); T[n] = g; t6[g] = n++; } else t6[g] = t6[b]; }
  if (n != nT6) DIE("pair6: %d types, file says %d", n, nT6); c6 = malloc(n * sizeof *c6); G6 = malloc(n * sizeof *G6); long sm = 0, sa = 0, st6 = 0;
  for (int t = 0; t < n; t++) { static int X[8192][3], im[8192]; int m = 0, key, fm, nm = 0; unkey6(T[t], a); memset(c6[t], 255, sizeof c6[t]);
    for (int x = 0; x < 64; x++) for (int y = x; y < 64; y++) for (int z = 0; z < 2; z++) { int b[8]; for (int i = 0; i < 6; i++) b[i] = a[i] | (x >> i & 1) << 6 | (y >> i & 1) << 7; b[6] = x | z << 7; b[7] = y | z << 6; if (!bad6(b, 8)) { X[m][0] = x; X[m][1] = y; X[m][2] = z; c6[t][x][y][z] = c6[t][y][x][z] = m++; } }
    if (fscanf(f, "%d %d", &key, &fm) != 2 || key != T[t] || fm != m) DIE("pair6 type %d: key %d, %d columns expected", t, T[t], m); M6[t] = m; sm += m; long tn = (long)m * (m + 1) / 2; st6 += tn;
    ll *Y = malloc(8L * m * K), *B = malloc(8 * tn), *R = G6[t] = calloc(tn, 8); if (!Y || !B || !R) DIE("memory"); for (long i = 0; i < (long)m * K; i++) if (fscanf(f, "%lld", &Y[i]) != 1 || Y[i] > 2000000000LL || Y[i] < -2000000000LL) DIE("pair6 factor of type %d", t);
    for (int i = 0; i < m; i++) { i128 z = 0; for (int k = 0; k < K; k++) z += (i128)Y[(long)i * K + k] * Y[(long)i * K + k]; if (z > INT64_MAX / 1440) DIE("pair6 type %d: factors too large for 64 bits", t); }   /* so every |<c_A, c_B>| x 1440 is below 2^63, also every partial sum below (absolute values: Cauchy) */
    for (int i = 0; i < m; i++) for (int j = 0; j <= i; j++) { ll z = 0; for (int k = 0; k < K; k++) z += Y[(long)i * K + k] * Y[(long)j * K + k]; B[tri(i, j)] = z; }
    for (int q = 0; q < 720; q++) for (int z = 0; z < 2; z++) if (key6(a, P6[q], z) == T[t]) nm++;
    if (nm < 1 || 1440 % nm) DIE("pair6 maps"); ll w = 1440 / nm; sa += nm;
    for (int q = 0; q < 720; q++) for (int z = 0; z < 2; z++) if (key6(a, P6[q], z) == T[t]) { for (int i = 0; i < m; i++) { int x = 0, y = 0; for (int k = 0; k < 6; k++) x |= ((X[i][0] >> P6[q][k] & 1) ^ z) << k, y |= ((X[i][1] >> P6[q][k] & 1) ^ z) << k; if ((im[i] = c6[t][x][y][X[i][2] ^ z]) < 0) DIE("pair6 columns not closed"); }
      for (int i = 0; i < m; i++) for (int j = 0; j <= i; j++) R[tri(i, j)] += w * B[tri(im[i], im[j])]; }
    free(B); free(Y); }
  char s[2]; if (fscanf(f, "%1s", s) == 1) DIE("pair6 file: text after the last type"); fclose(f); fprintf(stderr, "score10: pair6: %d types, %ld columns, %ld maps, rank %d, %.2f GB\n", n, sm, sa, K, st6 * 8e-9); }
/* columns of the pairs of the no vertices outside the 6-set w of a graph; returns the type */
static int flags6(const int *a, const int *w, const int *o, int no, int fl[4][4]) { int k = 0; for (int i = 1; i < 6; i++) for (int j = 0; j < i; j++) k = k << 1 | (a[w[i]] >> w[j] & 1); int t = t6[k]; if (t < 0) DIE("regular six"); const int *p = P6[q6[k]]; int f = f6[k], x[4];
  for (int u = 0; u < no; u++) { x[u] = 0; for (int i = 0; i < 6; i++) x[u] |= ((a[o[u]] >> w[p[i]] & 1) ^ f) << i; }
  for (int u = 0; u < no; u++) for (int v = u + 1; v < no; v++) if ((fl[u][v] = c6[t][x[u]][x[v]][(a[o[u]] >> o[v] & 1) ^ f]) < 0) DIE("pair6: no column"); return t; }
static int V9[84][9], V10[210][10]; static void sets6(void) { int a = 0, b = 0; for (int s = 0; s < 1024; s++) if (__builtin_popcount(s) == 6) { int i = 0, k = 6; for (int q = 0; q < 10; q++) V10[b][s >> q & 1 ? i++ : k++] = q; b++; if (s < 512) { i = 0; k = 6; for (int q = 0; q < 9; q++) V9[a][s >> q & 1 ? i++ : k++] = q; a++; } } }
static i128 win6(const int *a, int host) { i128 r = 0; for (int s = 0; s < 84; s++) { int l[4][4], t = flags6(a, V9[s], V9[s] + 6, 3, l), x = l[0][1], y = l[0][2], z = l[1][2]; ll *G = G6[t]; r += (i128)2 * (host - 8) * ((i128)G[tri(x, y)] + G[tri(x, z)] + G[tri(y, z)]) + G[tri(x, x)] + G[tri(y, y)] + G[tri(z, z)]; } return r; }
static i128 ten6(const int *a) { i128 r = 0; for (int s = 0; s < 210; s++) { int l[4][4], t = flags6(a, V10[s], V10[s] + 6, 4, l); ll *G = G6[t]; r += (i128)G[tri(l[0][1], l[2][3])] + G[tri(l[0][2], l[1][3])] + G[tri(l[0][3], l[1][2])]; } return r; }
static int nT, *M, *nA, (*col)[256]; static ll **Q; static i128 **Q16; static H hw, ht; static int perms[2 * 40320][9], np;
static void rec(const int *a, int f, int k, int *p, int used) { if (k == 8) { memcpy(perms[np], p, 32); perms[np++][8] = f; return; }
  for (int v = 0; v < 8; v++) if (!(used >> v & 1)) { int ok = 1; for (int i = 0; i < k && ok; i++) ok = (a[v] >> p[i] & 1) == ((a[k] >> i & 1) ^ f); if (ok) { p[k] = v; rec(a, f, k + 1, p, used | 1 << v); } } }
typedef struct { int t; uint8_t lb[8], f; } C8; static C8 type8(const int *b) { int lb[10], f; C8 r; int *q = at(&ht, ckey(b, 8, lb, &f, 0), 0); r.t = q ? *q : -1; for (int i = 0; i < 8; i++) r.lb[i] = lb[i]; r.f = f; return r; }
static i128 qv(int t, int i, int j) { long e = tri(i, j); return Q16[t] ? Q16[t][e] : Q[t][e]; }   /* the types whose charges exceed 64 bits are kept in 128 */
int main(int c, char **v) { if (c < 7) DIE("usage: score10 WINDOWS9.g6 TOTALS9.txt LINKS8.txt PAIR6.txt PART NPARTS [--list]"); int part = atoi(v[5]), parts = atoi(v[6]), list = c > 7; if (parts < 1 || part < -1 || part >= parts || (part < 0 && list)) DIE("part");
  static char ln[1 << 16]; hw = mk(); ht = mk(); int cap = 200000, nw = 0; int (*W)[9] = malloc(cap * sizeof *W); i128 *S = malloc(cap * sizeof *S); double *lb9 = malloc(cap * sizeof *lb9); FILE *f = fopen(v[1], "r"), *g = fopen(v[2], "r"); if (!f || !g) DIE("cannot open a file");
  while (fgets(ln, sizeof ln, f)) { graph h[10]; ln[strcspn(ln, " \r\n")] = 0; if (graphsize(ln) != 9 || nw == cap) DIE("window %d", nw + 1); stringtograph(ln, h, 1); for (int i = 0; i < 9; i++) { W[nw][i] = 0; for (int j = 0; j < 9; j++) if (ISELEMENT(&h[i], j)) W[nw][i] |= 1 << j; }
    if (bad6(W[nw], 9)) DIE("window %d has a regular six", nw + 1); int self; int *p = at(&hw, ckey(W[nw], 9, 0, 0, &self), 1); if (*p >= 0) DIE("window %d is there twice", nw + 1); *p = nw; lb9[nw] = 362880 / grp * (self ? 1 : 2);
    if (!fgets(ln, sizeof ln, g)) DIE("too few totals"); char *s = strchr(ln, ' '); if (!s || atoi(ln) != nw + 1) DIE("totals, line %d", nw + 1); S[nw++] = rdi(s + 1); }
  if (fgets(ln, sizeof ln, g)) DIE("too many totals"); fclose(f); fclose(g);
  int host, K; ll C8m; f = fopen(v[3], "r"); if (!f || fscanf(f, "%d %d %d %lld", &host, &K, &nT, &C8m) != 4 || C8m < 1 || host < 11 || K < 1 || K > 4096 || nT < 1 || nT > 100000) DIE("links file"); M = malloc(nT * 4); nA = malloc(nT * 4); col = malloc(nT * sizeof *col); Q = malloc(nT * sizeof *Q); Q16 = calloc(nT, sizeof *Q16); long sm = 0, sa = 0; int nbig = 0;
  for (int t = 0; t < nT; t++) { u64 key; int m, a[10], xs[256], n = 0, lb[10], fl; if (fscanf(f, "%lu %d", &key, &m) != 2) DIE("type %d", t); unkey(key, 8, a); if (ckey(a, 8, lb, &fl, 0) != key) DIE("type %d: key not canonical", t); int *p = at(&ht, key, 1); if (*p >= 0) DIE("type twice"); *p = t;
    for (int x = 0; x < 256; x++) { int e[9]; for (int i = 0; i < 8; i++) e[i] = a[i] | (x >> i & 1) << 8; e[8] = x; col[t][x] = bad6(e, 9) ? -1 : n; if (col[t][x] >= 0) xs[n++] = x; } if (n != m) DIE("type %d: %d patterns, file says %d", t, n, m);
    ll *Y = malloc(8L * m * K + 8); for (long i = 0; i < (long)m * K; i++) if (fscanf(f, "%lld", &Y[i]) != 1 || Y[i] > 2000000000LL || Y[i] < -2000000000LL) DIE("factor of type %d", t);
    i128 *B = malloc(16L * m * m + 16); for (int i = 0; i < m; i++) for (int j = i; j < m; j++) { i128 z = 0; for (int k = 0; k < K; k++) z += (i128)Y[(long)i * K + k] * Y[(long)j * K + k]; B[i * m + j] = z; }   /* < 2^12 * 2^62 */
    i128 *D = malloc(16L * m + 16); for (int i = 0; i < m; i++) D[i] = B[i * m + i]; for (int i = 0; i < m; i++) for (int j = i; j < m; j++) B[i * m + j] = B[j * m + i] = 2 * (i128)(host - 9) * B[i * m + j] + D[i] + D[j];
    np = 0; int q[8]; rec(a, 0, 0, q, 0); rec(a, 1, 0, q, 0); if (np < 1 || 80640 % np) DIE("maps"); nA[t] = np; M[t] = m; sm += m; sa += np; long tn = (long)m * (m + 1) / 2; ll *o = Q[t] = malloc(8L * tn + 8); int *im = malloc(4L * m); i128 *R = calloc((long)m * m + 1, 16);
    for (int z = 0; z < np; z++) { for (int i = 0; i < m; i++) { int y = 0; for (int k = 0; k < 8; k++) if ((xs[i] >> k & 1) ^ perms[z][8]) y |= 1 << perms[z][k]; if ((im[i] = col[t][y]) < 0) DIE("patterns not closed"); } for (int i = 0; i < m; i++) for (int j = 0; j < m; j++) R[i * m + j] += B[im[i] * m + im[j]]; }
    int big = 0; for (int i = 0; i < m; i++) for (int j = 0; j < i; j++) if (R[(long)i * m + j] != R[(long)j * m + i]) DIE("not symmetric"); for (int i = 0; i < m; i++) for (int j = 0; j <= i; j++) R[tri(i, j)] = R[(long)i * m + j];   /* in place: tri(i, j) <= i m + j, increasing */
    for (long i = 0; i < tn; i++) { if (R[i] > INT64_MAX || R[i] < INT64_MIN) big = 1; o[i] = (ll)R[i]; } if (big) { Q16[t] = R; free(o); Q[t] = 0; nbig++; } else free(R); free(im); free(D); free(B); free(Y); }
  if (fscanf(f, "%1s", ln) == 1) DIE("links file: text after the last type"); fclose(f); if (part <= 0) fprintf(stderr, "score10: host %d, %d windows, %d types (%d in 128 bits), %ld patterns, %ld maps, rank %d\n", host, nw, nT, nbig, sm, sa, K);
  int six = strcmp(v[4], "-") != 0; if (six) { load6(v[4], host); sets6(); } for (int w = 0; w < nw; w++) { S[w] = mul(80640, S[w]); if (six) S[w] = add(S[w], mul((i128)56 * C6m, win6(W[w], host))); }
  i128 m6 = (i128)56 * C6m * 2 * (host - 8) * (host - 9);
  if (part < 0) { int bad = 0; for (int i = 0; i < parts; i++) { pid_t q = fork(); if (q < 0) DIE("fork"); if (!q) { part = i; break; } } if (part < 0) { for (int i = 0; i < parts; i++) { int s; if (wait(&s) < 0) DIE("wait"); if (!WIFEXITED(s) || WEXITSTATUS(s)) bad++; } fprintf(stderr, bad ? "score10: FAIL: %d part(s)\n" : "score10: PASS: every total is negative in all parts\n", bad); return bad ? 1 : 0; } }
  long ext = 0, pos = 0; double labelled = 0; i128 best = 0; int have = 0, bw = 0, bx = 0; static int S9[9][256]; static C8 T9[9], P[36][128]; static int pu[36], pv[36], mp[36][10];
  for (int w = part; w < nw; w += parts) { int *a = W[w], map[10], b[10]; int ok[512], cnt = 0;
    for (int x = 0; x < 512; x++) { int e[10]; for (int i = 0; i < 9; i++) e[i] = a[i] | (x >> i & 1) << 9; e[9] = x; ok[x] = 1; for (int s = 0; s < 512 && ok[x]; s++) if (__builtin_popcount(s) == 5 && regular(e, s | 512)) ok[x] = 0; cnt += ok[x]; }
    if (!cnt) continue;
    memset(S9, 255, sizeof S9); memset(P, 255, sizeof P); int n = 0; for (int i = 0; i < 9; i++) for (int j = i + 1; j < 9; j++) { pu[n] = i; pv[n++] = j; }
    int m9[9][10]; for (int u = 0; u < 9; u++) { del(a, 9, 1 << u, m9[u], b); T9[u] = type8(b); if (T9[u].t < 0) DIE("type missing"); }
    for (int x = 0; x < 512; x++) if (ok[x]) { int e[10]; for (int i = 0; i < 9; i++) e[i] = a[i] | (x >> i & 1) << 9; e[9] = x; i128 s9 = S[w], tot = 0;
      for (int u = 0; u < 9; u++) { int y = (x & ((1 << u) - 1)) | x >> (u + 1) << u; if (S9[u][y] < 0) { del(e, 10, 1 << u, map, b); int *p = at(&hw, ckey(b, 9, 0, 0, 0), 0); if (!p) DIE("a deletion is no window"); S9[u][y] = *p; } s9 = add(s9, S[S9[u][y]]);
        C8 *t = &T9[u]; int pn = 0, po = 0; for (int i = 0; i < 8; i++) { int z = m9[u][t->lb[i]]; po |= ((a[u] >> z & 1) ^ t->f) << i; pn |= ((x >> z & 1) ^ t->f) << i; } int i = col[t->t][po], j = col[t->t][pn]; if (i < 0 || j < 0) DIE("pattern"); tot = add(tot, mul((i128)C8m * (80640 / nA[t->t]), qv(t->t, i, j))); }
      for (int k = 0; k < 36; k++) { int u = pu[k], z = pv[k], y = 0, h = 0; for (int i = 0; i < 9; i++) if (i != u && i != z) y |= (x >> i & 1) << h++; C8 *t = &P[k][y]; if (t->t < 0) { del(e, 10, 1 << u | 1 << z, map, b); *t = type8(b); if (t->t < 0) DIE("type missing"); memcpy(mp[k], map, 32); }
        int p1 = 0, p2 = 0; for (int i = 0; i < 8; i++) { int q = mp[k][t->lb[i]]; p1 |= ((e[u] >> q & 1) ^ t->f) << i; p2 |= ((e[z] >> q & 1) ^ t->f) << i; } int i = col[t->t][p1], j = col[t->t][p2]; if (i < 0 || j < 0) DIE("pattern"); tot = add(tot, mul((i128)C8m * (80640 / nA[t->t]), qv(t->t, i, j))); }
      tot = add(tot, s9); if (six) tot = add(tot, mul(m6, ten6(e))); ext++; labelled += lb9[w]; if (tot >= 0) pos++; if (!have || tot > best) best = tot, have = 1, bw = w + 1, bx = x; if (list) printf("%d %d %s\n", w + 1, x, str(tot)); } }
  fprintf(stderr, "score10: part %d of %d: extensions %ld, labelled %.0f, largest total %s (window %d, pattern %d), totals >= 0: %ld\n", part, parts, ext, labelled, have ? str(best) : "none", bw, bx, pos); return pos ? 1 : 0; }
