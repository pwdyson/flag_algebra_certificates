/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* score9.c -- exact window scores of the nine-vertex certificates in this repository (file format: METHOD.md).
 *
 * It began as an independent scorer for Engoy's N_6 <= 36 certificate (github.com/TheodorNEngoy/six-people, 36/),
 * written from the note there (six.pdf: formulas (1) and (2)) and the encoding section of the README there only;
 * none of the programs there is used. "The note" and "the README" in the comments below are those two. The families,
 * the degree line, the one-orientation mode and the cap lines were added for this repository. For each 9-vertex window it computes the sum of the score over all
 * 9! orderings and both coin outcomes (the graph and its complement), with host order n from the file.
 *
 * Score of one ordered sample v_1..v_9 (one orientation):
 *  square term (w, r, mask, k, flag, q): counts only when v_1..v_r (the roots, v_{i+1} as vertex i) induce the
 *    labelled graph `mask`; its value is then w * f(A) * sum_{j=0..k} C(k,j) C(N-k,k-j) f(B_j), N = n - r, A = positions r+1..r+k,
 *    B_j = the last j positions of A and the next k-j positions; f(X) = q[index(flag, roots, X)].
 *  local term t = 2, 3: counts only when no two of v_1..v_t are adjacent; its value is then
 *    sum_{k=0..8-t} C(n-t,k) 1{A_k in J} w_t[type(G[A_k])], A_k = positions t+1..t+k, J = common
 *    neighbours of the roots (inside the window).
 * Edge bit for vertices i > j: i(i-1)/2 + j (README). Window input: graph6 (n = 9), whose bit order is
 * the same, or decimal masks (--mask).
 *
 * Two evaluations:
 *  --literal : the definition above, summed over all 9! permutations x 2 orientations (slow; tests)
 *  default   : the same sum regrouped: per ordered root tuple, a pair of k-sets (A, B) with |A n B| = j
 *              arises from j! (k-j)! (k-j)! (9 - r - 2k + j)! orderings; a local k-set from k! (9-t-k)!.
 * Output per window: "<line> <total> <orientation 0> <orientation 1>" (orientation 0 = as given).
 * Self-checks: window has no regular induced 6-vertex subgraph; type counts 120 / 11 / 27 / 90; every
 * local type met is listed; index ranges; terms of flag rooted3 have independent roots.
 * Build: cc -std=c11 -O2 -Wall -o score9 score9.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;
typedef long long ll;

static void die(const char *m) { fprintf(stderr, "score9: %s\n", m); exit(1); }

/* ---------- certificate ---------- */
enum { F_LINKS, F_PAIR, F_ROOTED3, F_SHAPE4, F_TAILS };
typedef struct { int r, k, flag; uint32_t mask; ll w; int qlen; ll *q; } Term;
static int tails_n(int r, int k, uint32_t mask);   /* number of tail types (defined with the tables below) */
static Term *T; static int NT; static int HOST, WIN;
/* family (environment CG9_FAMILY, as cg9r; 2026-12-16): forbidden regular induced orders FAM_LO..FAM_HI -- eq6 6..6
   (default, as before), ge6 6..9, ge7 7..9, ge8 8..9, eq7 7..7, ge5 5..9, eq5 5..5. The local (pool) types and J
   lists are built for eq6 / ge6 only (a ge7 / ge8 window may hold an induced C4 or K5 in a common neighbourhood, a
   ge5 / eq5 one an induced C4 in J): for the other families every pool weight must be 0 and the local terms are
   skipped (NOLOCAL; exact, as each term is a multiple of a pool weight). */
static int FAM_LO = 6, FAM_HI = 6, NOLOCAL = 0;
static ll *pool[4]; static int poollen[4];
/* DEG (2026-12-19): optional certificate line "deg a b L": the host's degrees all lie in [a, b] (a lemma outside this
   program, e.g. ge6 from T_ge(5,6) = 20 and no order-21 degree-18 vertex: [n - 18, 17]), so
   sum_v (deg v - a)(b - deg v) >= 0. Per ordered sample o (one orientation) the term is
   L [ (a + b - 1)(n - 1) A(o0,o1) - (n - 1)(n - 2) A(o0,o1) A(o0,o2) - a b ]; summed over the host's ordered 9-tuples
   it is L (n - 1)! / (n - 9)! sum_v (deg v - a)(b - deg v) >= 0 (the complement orientation scores the complement
   host, degrees n - 1 - deg: in [a, b] too only if a + b = n - 1, which read_cert requires). Regrouped per window: sum over v of
   L [ (a + b - 1)(n - 1) 7! d - (n - 1)(n - 2) 6! d (d - 1) - a b 8! ], d = degree of v in the window. */
static int HASDEG, DEGA, DEGB; static ll DEGL;
/* ONE ORIENTATION (2026-12-20, for families not closed under complements, e.g. eq656 = eq6(5,6): no K5 and no regular
   six). With CG9_FAMILY=eq656 (or CG9_ONEORIENT=1 with any family) the coin step is dropped: a window's total is the
   sum over its 9! orderings of ONE orientation (the graph as given). The complement-side local terms, which before
   came from pool 2 on the complement orientation, get their own weights: certificate line "poolc 2 135 w_0 .. w_134".
   Pool 2c term of an ordered sample: zero unless v_1 ~ v_2 (adjacent); else
   sum_{k=0..6} C(n-2,k) 1{A_k inside J'} wc[ctype(A_k)], J' = the common NON-neighbours of v_1, v_2 in the window and
   ctype = the local type of A_k in the COMPLEMENT graph (in the complement v_1, v_2 are non-adjacent and J' is their
   common neighbourhood: this is pool 2 of the complement orientation with weights wc). Its mean is
   sum_{A subset J'} wc[ctype(A)] >= 0, checked by local_check on the complement-side J list.
   Output columns in this mode: "<line> <total> <squares + pool 2 + pool 3 + deg> <pool 2c>".
   The deg line needs no a + b = n - 1 here (one orientation). FAM_K5: the window must also have no K5 (eq656). */
static int ONE = 0, FAM_K5 = 0; static ll *poolc2; static int poolc2len;
/* CAP (2026-12-21): optional lines "cap k mask B nt rmask_1 w_1 .. rmask_nt w_nt", w >= 0. Lemma outside this program:
   in every host of the family (closed under complement, or scored in ONE orientation) at most B vertices are adjacent
   to none of an induced copy of S, the graph on k vertices with adjacency mask `mask`. Per ordered sample: zero unless v_1..v_k have mask `mask`;
   else with R = v_1..v_8, x = v_9, P = the common non-neighbours of v_1..v_k:
   w[type(R)] (B - |P n R| - (n - 8) 1{x in P}), type(R) = the class of R's 28-bit mask under Aut(S) x Sym(v_{k+1}..v_8),
   given by any member rmask. For a fixed R, summed over the n - 8 choices of x: w (n - 8) (B - |P|) >= 0.
   Here the class is the least 28-bit mask over all those relabellings (brute force, memoised by labelled mask). */
typedef struct { int k, B, np, mult, nt; uint32_t mask; int (*pm)[8]; uint32_t *key; ll *val; uint32_t H, n; } Cap;
static Cap CP[32]; static int NCAP;
static uint32_t cap_canon(const Cap *c, uint32_t m);
static ll *cap_slot(Cap *c, uint32_t m, int *isnew);
static void cap_read(FILE *f, int k, int mask);
static i128 cap_literal(const int *o);
static i128 cap_fast(void);

static int cmp_term(const void *a, const void *b) {
    const Term *x = a, *y = b;
    if (x->r != y->r) return x->r - y->r;
    return (x->mask > y->mask) - (x->mask < y->mask);
}
static void find_range(int r, uint32_t mask, int *lo, int *hi) {   /* terms sorted by (r, mask) */
    int a = 0, b = NT;
    while (a < b) { int m = (a + b) / 2; if (T[m].r < r || (T[m].r == r && T[m].mask < mask)) a = m + 1; else b = m; }
    *lo = a; b = NT;
    int c = a;
    while (c < b) { int m = (c + b) / 2; if (T[m].r < r || (T[m].r == r && T[m].mask <= mask)) c = m + 1; else b = m; }
    *hi = c;
}

static void read_cert(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) die("cannot open certificate");
    if (fscanf(f, "%d %d %d", &HOST, &WIN, &NT) != 3) die("bad header");
    if (WIN != 9) die("window must be 9");
    T = calloc(NT, sizeof *T);
    for (int i = 0; i < NT; i++) {
        char flag[32]; unsigned long mask;
        Term *t = &T[i];
        if (fscanf(f, "%d %d %lu %31s %lld %d", &t->r, &t->k, &mask, flag, &t->w, &t->qlen) != 6) die("bad term");
        t->mask = (uint32_t)mask;
        if (!strcmp(flag, "links")) t->flag = F_LINKS;
        else if (!strcmp(flag, "pair")) t->flag = F_PAIR;
        else if (!strcmp(flag, "rooted3")) t->flag = F_ROOTED3;
        else if (!strcmp(flag, "shape4")) t->flag = F_SHAPE4;
        else if (!strcmp(flag, "tails")) t->flag = F_TAILS;
        else die("unsupported flag (not used by graph36: triple, edges)");
        t->q = malloc(sizeof(ll) * t->qlen);
        for (int j = 0; j < t->qlen; j++) if (fscanf(f, "%lld", &t->q[j]) != 1) die("bad q");
        if (t->w <= 0) die("nonpositive weight");
        if (t->r + 2 * t->k > 9) die("r + 2k > 9");
        int want = -1;
        if (t->flag == F_LINKS) { if (t->k != 1) die("links k"); want = 1 << t->r; }
        if (t->flag == F_PAIR) { if (t->k != 2) die("pair k"); want = (1 << t->r) * ((1 << t->r) + 1); }
        if (t->flag == F_ROOTED3) { if (t->k != 3 || t->r != 2 || t->mask != 0) die("rooted3 needs 2 independent roots, k 3"); want = 120; }
        if (t->flag == F_SHAPE4) { if (t->k != 4 || t->r != 0) die("shape4"); want = 11; }
        if (t->flag == F_TAILS) want = tails_n(t->r, t->k, t->mask);
        if (t->qlen != want) die("q length does not match the README's index range");
    }
    char tag[16]; int t, len;
    while (fscanf(f, "%15s %d %d", tag, &t, &len) == 3) {
        if (!strcmp(tag, "deg")) {          /* "deg a b L" (2026-12-19): see DEG below */
            if (HASDEG) die("two deg lines");
            if (fscanf(f, "%lld", &DEGL) != 1 || DEGL < 0 || t < 0 || len < t) die("bad deg line (deg a b L, L >= 0)");
            DEGA = t; DEGB = len; HASDEG = 1; continue;
        }
        if (!strcmp(tag, "poolc")) {        /* "poolc 2 135 ..." (2026-12-20): see ONE ORIENTATION */
            if (t != 2 || len != 135 || poolc2) die("bad poolc line (poolc 2 135 w_0 .. w_134, at most one)");
            poolc2 = malloc(sizeof(ll) * len); poolc2len = len;
            for (int j = 0; j < len; j++) if (fscanf(f, "%lld", &poolc2[j]) != 1) die("bad poolc entry");
            continue;
        }
        if (!strcmp(tag, "cap")) { cap_read(f, t, len); continue; }       /* 2026-12-21: see CAP */
        if (strcmp(tag, "pool") || t < 2 || t > 3) die("bad pool");
        pool[t] = malloc(sizeof(ll) * len); poollen[t] = len;
        for (int j = 0; j < len; j++) if (fscanf(f, "%lld", &pool[t][j]) != 1) die("bad pool entry");
    }
    fclose(f);
    if (poollen[2] != 135 || poollen[3] != 45) die("pool lengths (expect 135, 45)");
    if (HASDEG && !ONE && DEGA + DEGB != HOST - 1) die("deg a b: a + b must be n - 1 (the complement orientation)");
    if (poolc2 && !ONE) die("a poolc line needs one-orientation mode (CG9_FAMILY=eq656 or CG9_ONEORIENT=1)");
    /* cap lines in ONE mode: the terms count once, in the window's own orientation (literal_one returns early for CPART,
       fast_cpart has no cap terms); the cap lemma is then needed for S and the host as given only */
    if (ONE && !poolc2) { poolc2 = calloc(135, sizeof(ll)); poolc2len = 135; }   /* absent = all zero */
    qsort(T, NT, sizeof *T, cmp_term);
}

/* ---------- small-graph tables ---------- */
static inline int bitpos(int i, int j) { return i * (i - 1) / 2 + j; }   /* i > j */
static uint32_t mask_of(const uint16_t *adj, const int *v, int s) {   /* labelled mask of v[0..s-1] */
    uint32_t m = 0;
    for (int i = 1; i < s; i++) for (int j = 0; j < i; j++) if (adj[v[i]] >> v[j] & 1) m |= 1u << bitpos(i, j);
    return m;
}
static int perms[7][5040][7], nperm[7];
static void gen_perms(void) {
    for (int s = 0; s <= 6; s++) {
        int p[7]; for (int i = 0; i < s; i++) p[i] = i;
        int c = 0;
        for (;;) {   /* lexicographic next permutation */
            memcpy(perms[s][c++], p, sizeof p);
            int i = s - 2; while (i >= 0 && p[i] > p[i + 1]) i--;
            if (i < 0) break;
            int j = s - 1; while (p[j] < p[i]) j--;
            int x = p[i]; p[i] = p[j]; p[j] = x;
            for (int a = i + 1, b = s - 1; a < b; a++, b--) { x = p[a]; p[a] = p[b]; p[b] = x; }
        }
        nperm[s] = c;
    }
}
static uint32_t permute_mask(uint32_t m, int s, const int *p) {   /* graph on positions p[0..s-1] of m */
    uint32_t r = 0;
    for (int i = 1; i < s; i++) for (int j = 0; j < i; j++) {
        int a = p[i], b = p[j]; int hi = a > b ? a : b, lo = a > b ? b : a;
        if (m >> bitpos(hi, lo) & 1) r |= 1u << bitpos(i, j);
    }
    return r;
}
static uint32_t *least[7];          /* least mask over all relabellings, s <= 6 */
static int *ltype[7];               /* local type index of a least mask, -1 if not listed */
static uint32_t shape4_list[11], rooted3_list[120];
static int deg_of(uint32_t m, int s, int v) {
    int d = 0; for (int u = 0; u < s; u++) if (u != v) { int hi = u > v ? u : v, lo = u > v ? v : u; d += m >> bitpos(hi, lo) & 1; } return d;
}
static int has_induced_c4(uint32_t m, int s) {
    for (int a = 0; a < s; a++) for (int b = a + 1; b < s; b++) for (int c = b + 1; c < s; c++) for (int d = c + 1; d < s; d++) {
        int v[4] = {a, b, c, d}; uint32_t x = permute_mask(m, 4, v);
        int e = __builtin_popcount(x), ok = e == 4;
        for (int i = 0; i < 4 && ok; i++) if (deg_of(x, 4, i) != 2) ok = 0;
        if (ok) return 1;
    }
    return 0;
}
static int has_k5(uint32_t m, int s) {
    for (int a = 0; a < s; a++) for (int b = a + 1; b < s; b++) for (int c = b + 1; c < s; c++) for (int d = c + 1; d < s; d++) for (int e = d + 1; e < s; e++) {
        int v[5] = {a, b, c, d, e}; if (__builtin_popcount(permute_mask(m, 5, v)) == 10) return 1;
    }
    return 0;
}
static int is_regular(uint32_t m, int s) { int d = deg_of(m, s, 0); for (int v = 1; v < s; v++) if (deg_of(m, s, v) != d) return 0; return 1; }
static int cmp_u32(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

static void build_tables(void) {
    gen_perms();
    for (int s = 0; s <= 6; s++) {
        int nb = s * (s - 1) / 2; uint32_t M = 1u << nb;
        least[s] = malloc(sizeof(uint32_t) * M); ltype[s] = malloc(sizeof(int) * M);
        for (uint32_t m = 0; m < M; m++) {
            uint32_t best = m;
            for (int p = 0; p < nperm[s]; p++) { uint32_t x = permute_mask(m, s, perms[s][p]); if (x < best) best = x; }
            least[s][m] = best; ltype[s][m] = -1;
        }
    }
    /* local types: 0 empty, 1 singleton, 2-3 pairs by edges, 4-7 triples by edges, 8-17 four-vertex types by
       sorted degree string (C4 = 2222 excluded), 18-44 five-vertex (no induced C4, no K5) by least mask,
       45-134 six-vertex (also not regular) by least mask */
    ltype[0][0] = 0; ltype[1][0] = 1;
    for (uint32_t m = 0; m < 2; m++) ltype[2][m] = 2 + (int)m;
    for (uint32_t m = 0; m < 8; m++) ltype[3][m] = 4 + __builtin_popcount(m);
    const char *order4[10] = {"0000", "0011", "0112", "0222", "1113", "1111", "1122", "1223", "2233", "3333"};
    for (uint32_t m = 0; m < 64; m++) {
        int d[4]; for (int v = 0; v < 4; v++) d[v] = deg_of(m, 4, v);
        for (int a = 0; a < 4; a++) for (int b = a + 1; b < 4; b++) if (d[b] < d[a]) { int x = d[a]; d[a] = d[b]; d[b] = x; }
        char str[5]; for (int v = 0; v < 4; v++) str[v] = '0' + d[v]; str[4] = 0;
        for (int i = 0; i < 10; i++) if (!strcmp(str, order4[i])) ltype[4][m] = 8 + i;
        if (strcmp(str, "2222") && ltype[4][m] < 0) die("four-vertex degree string not in the README list");
    }
    for (int s = 5; s <= 6; s++) {
        uint32_t M = 1u << (s * (s - 1) / 2), *list = malloc(sizeof(uint32_t) * M); int c = 0;
        for (uint32_t m = 0; m < M; m++) if (least[s][m] == m && !has_induced_c4(m, s) && !has_k5(m, s) && !(s == 6 && is_regular(m, 6))) list[c++] = m;
        if (c != (s == 5 ? 27 : 90)) { fprintf(stderr, "s %d types %d\n", s, c); die("local type count"); }
        qsort(list, c, sizeof *list, cmp_u32);
        for (uint32_t m = 0; m < M; m++) {
            uint32_t *p = bsearch(&least[s][m], list, c, sizeof *list, cmp_u32);
            if (p) ltype[s][m] = (s == 5 ? 18 : 45) + (int)(p - list);
        }
        free(list);
    }
    /* shape4: the 11 graphs on four vertices by least mask */
    { int c = 0; for (uint32_t m = 0; m < 64; m++) if (least[4][m] == m) shape4_list[c++] = m; if (c != 11) die("shape4 count"); }
    /* rooted3: five vertices, roots 0 and 1 independent, least mask over the 6 orders of vertices 2, 3, 4 */
    {
        uint32_t seen[1024]; int c = 0;
        for (uint32_t m = 0; m < 1024; m++) {
            if (m & 1) continue;                         /* bit of the pair (1,0): roots independent */
            uint32_t best = 0xffffffff;
            for (int p = 0; p < 6; p++) { int v[5] = {0, 1, 2 + perms[3][p][0], 2 + perms[3][p][1], 2 + perms[3][p][2]}; uint32_t x = permute_mask(m, 5, v); if (x < best) best = x; }
            int dup = 0; for (int i = 0; i < c; i++) if (seen[i] == best) dup = 1;
            if (!dup) seen[c++] = best;
        }
        if (c != 120) die("rooted3 type count");
        qsort(seen, c, sizeof *seen, cmp_u32); memcpy(rooted3_list, seen, sizeof rooted3_list);
    }
}

/* ---------- tails (2026-12-16) ----------
 * Flag "tails": r labelled roots with adjacency mask `mask`, a k-set X of the other vertices (r + k <= 6,
 * r + 2k <= 9). The type of X is the least mask of the (r+k)-vertex graph (roots 0..r-1 in order, then X) over
 * the k! orders of X; the q index is the position of that least mask in the increasing list of all least masks
 * with root part `mask`. (r, k, mask) = (2, 3, 0) gives exactly the rooted3 list and (0, 4, 0) the shape4 list;
 * (3, 3, *) has 816 types and (1, 4, 0) 90 (Burnside). Same definition in cg9r.c. */
typedef struct { int r, k; uint32_t mask; int n; int *T; } Tails;
static Tails TL[16]; static int NTL;
static Tails *tails_get(int r, int k, uint32_t mask) {
    for (int i = 0; i < NTL; i++) if (TL[i].r == r && TL[i].k == k && TL[i].mask == mask) return &TL[i];
    if (r < 0 || k < 1 || r + k > 6 || r + 2 * k > 9) die("tails: needs r + k <= 6 and r + 2k <= 9");
    if (NTL == 16) die("tails: too many tables");
    int s = r + k, nb = s * (s - 1) / 2, rb = r * (r - 1) / 2; uint32_t M = 1u << nb, RB = (1u << rb) - 1;
    if (mask & ~RB) die("tails: root mask out of range");
    gen_perms();
    uint32_t *lm = malloc(sizeof(uint32_t) * M), *lst = malloc(sizeof(uint32_t) * M); int *T = malloc(sizeof(int) * M), c = 0;
    if (!lm || !lst || !T) die("memory");
    for (uint32_t m = 0; m < M; m++) {
        lm[m] = 0xffffffff; T[m] = -1;
        if ((m & RB) != mask) continue;
        for (int p = 0; p < nperm[k]; p++) {
            int v[6]; for (int i = 0; i < r; i++) v[i] = i;
            for (int i = 0; i < k; i++) v[r + i] = r + perms[k][p][i];
            uint32_t x = permute_mask(m, s, v); if (x < lm[m]) lm[m] = x;
        }
        if (lm[m] == m) lst[c++] = m;      /* m ascending: lst is increasing */
    }
    for (uint32_t m = 0; m < M; m++) if (lm[m] != 0xffffffff) {
        uint32_t *q = bsearch(&lm[m], lst, c, sizeof *lst, cmp_u32); if (!q) die("tails table"); T[m] = (int)(q - lst);
    }
    free(lm); free(lst);
    Tails *t = &TL[NTL++]; t->r = r; t->k = k; t->mask = mask; t->n = c; t->T = T; return t;
}
static int tails_n(int r, int k, uint32_t mask) { return tails_get(r, k, mask)->n; }

/* ---------- indices ---------- */
static uint16_t ADJ[9];
static int idx_of(int flag, const int *roots, int r, const int *x, int k) {
    if (flag == F_TAILS) {
        int v[6]; for (int i = 0; i < r; i++) v[i] = roots[i];
        for (int i = 0; i < k; i++) v[r + i] = x[i];
        uint32_t m = mask_of(ADJ, v, r + k);
        int t = tails_get(r, k, m & ((1u << (r * (r - 1) / 2)) - 1))->T[m];
        if (t < 0) die("tails type not found"); return t;
    }
    if (flag == F_LINKS) {
        int l = 0; for (int i = 0; i < r; i++) if (ADJ[x[0]] >> roots[i] & 1) l |= 1 << i; return l;
    }
    if (flag == F_PAIR) {
        int la = 0, lb = 0;
        for (int i = 0; i < r; i++) { if (ADJ[x[0]] >> roots[i] & 1) la |= 1 << i; if (ADJ[x[1]] >> roots[i] & 1) lb |= 1 << i; }
        if (la > lb) { int t = la; la = lb; lb = t; }
        int e = ADJ[x[0]] >> x[1] & 1, R = 1 << r, idx = 0;
        for (int a = 0; a < la; a++) idx += 2 * (R - a);      /* triples (a', b, e) with a' < a */
        return idx + 2 * (lb - la) + e;
    }
    if (flag == F_ROOTED3) {
        uint32_t best = 0xffffffff;
        for (int p = 0; p < 6; p++) {
            int v[5] = {roots[0], roots[1], x[perms[3][p][0]], x[perms[3][p][1]], x[perms[3][p][2]]};
            uint32_t m = mask_of(ADJ, v, 5); if (m < best) best = m;
        }
        uint32_t *q = bsearch(&best, rooted3_list, 120, sizeof(uint32_t), cmp_u32);
        if (!q) die("rooted3 type not found"); return (int)(q - rooted3_list);
    }
    if (flag == F_SHAPE4) {
        uint32_t m = least[4][mask_of(ADJ, x, 4)];
        for (int i = 0; i < 11; i++) if (shape4_list[i] == m) return i;
        die("shape4 not found");
    }
    die("flag"); return -1;
}
static int local_type(const int *x, int s) {
    if (s > 6) die("local set too large");
    int v[6]; memcpy(v, x, sizeof(int) * s);
    for (int a = 0; a < s; a++) for (int b = a + 1; b < s; b++) if (v[b] < v[a]) { int t = v[a]; v[a] = v[b]; v[b] = t; }
    int t = ltype[s][mask_of(ADJ, v, s)];
    if (t < 0) die("local set of an unlisted type (an induced C4 or K5 here would make a regular six)");
    return t;
}
static int local_type_c(const int *x, int s) {   /* type of the set in the complement graph (pool 2c, literal path) */
    if (s > 6) die("local set too large");
    int v[6]; memcpy(v, x, sizeof(int) * s);
    for (int a = 0; a < s; a++) for (int b = a + 1; b < s; b++) if (v[b] < v[a]) { int t = v[a]; v[a] = v[b]; v[b] = t; }
    uint32_t all = (1u << (s * (s - 1) / 2)) - 1;
    int t = ltype[s][mask_of(ADJ, v, s) ^ all];
    if (t < 0) die("pool 2c: local set of an unlisted type in the complement");
    return t;
}
static ll binom(int a, int b) { if (b < 0 || a < 0 || b > a) return 0; ll r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; }
static ll fact(int a) { ll r = 1; for (int i = 2; i <= a; i++) r *= i; return r; }

/* ---------- literal evaluation of one ordered sample ---------- */
static int used_r[10];
static int CPART;                  /* ONE mode: 0 = squares + pools 2/3 + deg, 1 = pool 2c only */
static i128 literal_one(const int *o) {
    i128 s = 0;
    if (CPART) {                   /* pool 2c, from its definition (no complemented adjacency built) */
        if (!(ADJ[o[0]] >> o[1] & 1)) return 0;
        uint16_t J = 0x1ff & ~ADJ[o[0]] & ~ADJ[o[1]] & ~(1u << o[0]) & ~(1u << o[1]);
        for (int k = 0; k <= 6; k++) {
            if (k > 0 && !(J >> o[2 + k - 1] & 1)) break;
            s += (i128)binom(HOST - 2, k) * poolc2[local_type_c(o + 2, k)];
        }
        return s;
    }
    for (int r = 0; r <= 9; r++) {
        if (!used_r[r]) continue;
        int lo, hi; find_range(r, mask_of(ADJ, o, r), &lo, &hi);
        for (int ti = lo; ti < hi; ti++) {
            Term *t = &T[ti]; int k = t->k, N = HOST - r;
            ll fA = t->q[idx_of(t->flag, o, r, o + r, k)];
            i128 acc = 0;
            for (int j = 0; j <= k; j++) {
                int B[4], c = 0;
                for (int p = r + k - j; p < r + k; p++) B[c++] = o[p];
                for (int p = r + k; p < r + 2 * k - j; p++) B[c++] = o[p];
                acc += (i128)binom(k, j) * binom(N - k, k - j) * t->q[idx_of(t->flag, o, r, B, k)];
            }
            s += (i128)t->w * fA * acc;
        }
    }
    for (int t = 2; t <= 3 && !NOLOCAL; t++) {
        int indep = 1;
        for (int a = 0; a < t; a++) for (int b = a + 1; b < t; b++) if (ADJ[o[a]] >> o[b] & 1) indep = 0;
        if (!indep) continue;
        uint16_t J = 0x1ff; for (int a = 0; a < t; a++) J &= ADJ[o[a]];
        for (int k = 0; k <= 8 - t; k++) {
            if (k > 0 && !(J >> o[t + k - 1] & 1)) break;
            s += (i128)binom(HOST - t, k) * pool[t][local_type(o + t, k)];
        }
    }
    if (HASDEG) {                           /* DEG, per ordered sample */
        int a01 = ADJ[o[0]] >> o[1] & 1, a02 = ADJ[o[0]] >> o[2] & 1;
        s += (i128)DEGL * ((i128)(DEGA + DEGB - 1) * (HOST - 1) * a01 - (i128)(HOST - 1) * (HOST - 2) * a01 * a02
                           - (i128)DEGA * DEGB);
    }
    if (NCAP) s += cap_literal(o);
    return s;
}
/* ---------- CAP ---------- */
static uint32_t cap_canon(const Cap *c, uint32_t m) {
    uint32_t best = 0xffffffff;
    for (int p = 0; p < c->np; p++) {
        const int *q = c->pm[p]; uint32_t r = 0;
        for (int i = 1; i < 8; i++) for (int j = 0; j < i; j++) {
            int a = q[i], b = q[j]; if (m >> (a > b ? bitpos(a, b) : bitpos(b, a)) & 1) r |= 1u << bitpos(i, j); }
        if (r < best) best = r;
    }
    return best;
}
static ll *cap_slot(Cap *c, uint32_t m, int *isnew) {    /* memo: labelled mask -> weight; keys stored + 1 */
    if (c->n * 2 >= c->H) {
        uint32_t oh = c->H, *ok = c->key; ll *ov = c->val; c->H = oh ? 2 * oh : 1u << 16; c->n = 0;
        c->key = calloc(c->H, sizeof *c->key); c->val = calloc(c->H, sizeof *c->val); if (!c->key || !c->val) die("memory");
        for (uint32_t i = 0; i < oh; i++) if (ok[i]) { int d; *cap_slot(c, ok[i] - 1, &d) = ov[i]; }
        free(ok); free(ov);
    }
    uint32_t h = (m * 2654435761u) & (c->H - 1);
    while (c->key[h] && c->key[h] != m + 1) h = (h + 1) & (c->H - 1);
    *isnew = !c->key[h]; if (*isnew) { c->key[h] = m + 1; c->n++; }
    return &c->val[h];
}
static void cap_read(FILE *f, int k, int mask) {
    if (NCAP == 32) die("too many cap lines");
    Cap *c = &CP[NCAP++]; c->k = k; c->mask = (uint32_t)mask;
    if (k < 1 || k > 6 || mask < 0 || mask >> (k * (k - 1) / 2)) die("cap: k 1..6 and its mask");
    if (fscanf(f, "%d %d", &c->B, &c->nt) != 2 || c->B < 0 || c->nt < 0) die("bad cap line (cap k mask B nt rmask w ..)");
    c->pm = malloc(40320 * sizeof *c->pm); if (!c->pm) die("memory");
    int p[8]; for (int i = 0; i < 8; i++) p[i] = i;
    for (;;) {                             /* permutations of 0..7 keeping {0..k-1} and the graph S */
        int ok = 1;
        for (int i = 0; i < k && ok; i++) if (p[i] >= k) ok = 0;
        if (ok && permute_mask(c->mask, k, p) != c->mask) ok = 0;
        if (ok) memcpy(c->pm[c->np++], p, sizeof p);
        int i = 6; while (i >= 0 && p[i] > p[i + 1]) i--;
        if (i < 0) break;
        int j = 7; while (p[j] < p[i]) j--;
        int x = p[i]; p[i] = p[j]; p[j] = x;
        for (int a = i + 1, b = 7; a < b; a++, b--) { x = p[a]; p[a] = p[b]; p[b] = x; }
    }
    c->mult = c->np;                       /* |Aut S| (8 - k)! orderings of R per copy of S */
    for (int i = 0; i < c->nt; i++) {
        unsigned long m; ll w; int d;
        if (fscanf(f, "%lu %lld", &m, &w) != 2 || w < 0 || m >> 28 || (m & ((1u << (k * (k - 1) / 2)) - 1)) != c->mask) die("bad cap entry");
        ll *s = cap_slot(c, cap_canon(c, (uint32_t)m), &d); if (!d) die("cap: a type listed twice"); *s = w;
    }
}
static ll cap_weight(Cap *c, uint32_t m) {
    int d; ll *s = cap_slot(c, m, &d); if (!d) return *s;
    uint32_t r = cap_canon(c, m); ll w = 0;
    if (r != m) w = cap_weight(c, r);      /* r is its own least mask: no further recursion */
    return *cap_slot(c, m, &d) = w;        /* an unlisted type has weight 0 */
}
static i128 cap_one(Cap *c, const int *v, int x) {   /* v[0..7] = R, S first */
    uint32_t m = mask_of(ADJ, v, 8); int u = 0, in = 1;
    ll w = cap_weight(c, m); if (!w) return 0;
    for (int i = c->k; i < 8; i++) { int z = 1; for (int j = 0; j < c->k; j++) if (ADJ[v[i]] >> v[j] & 1) z = 0; u += z; }
    for (int j = 0; j < c->k; j++) if (ADJ[x] >> v[j] & 1) in = 0;
    return (i128)w * (c->B - u - (in ? HOST - 8 : 0));
}
static i128 cap_literal(const int *o) {
    i128 s = 0;
    for (int i = 0; i < NCAP; i++) if (mask_of(ADJ, o, CP[i].k) == CP[i].mask) s += cap_one(&CP[i], o, o[8]);
    return s;
}
static void cap_rec(Cap *c, int d, int *v, unsigned used, uint16_t *seen, int *ns, i128 *acc) {
    if (d == c->k) {                       /* one ordering per vertex set S */
        for (int i = 0; i < *ns; i++) if (seen[i] == used) return;
        seen[(*ns)++] = (uint16_t)used;
        for (int x = 0; x < 9; x++) if (!(used >> x & 1)) {
            int n = c->k; for (int y = 0; y < 9; y++) if (y != x && !(used >> y & 1)) v[n++] = y;
            *acc += (i128)c->mult * cap_one(c, v, x);
        }
        return;
    }
    for (int y = 0; y < 9; y++) if (!(used >> y & 1)) {
        int ok = 1; for (int j = 0; j < d; j++) if ((ADJ[y] >> v[j] & 1) != (c->mask >> bitpos(d, j) & 1)) ok = 0;
        if (ok) { v[d] = y; cap_rec(c, d + 1, v, used | 1u << y, seen, ns, acc); }
    }
}
static i128 cap_fast(void) {
    i128 s = 0; int v[9]; uint16_t seen[126];
    for (int i = 0; i < NCAP; i++) { int ns = 0; cap_rec(&CP[i], 0, v, 0, seen, &ns, &s); }
    return s;
}
static i128 literal_orientation(void) {
    i128 s = 0;
    /* all 9! permutations, lexicographic */
    int o[9]; for (int i = 0; i < 9; i++) o[i] = i;
    for (;;) {
        s += literal_one(o);
        int i = 7; while (i >= 0 && o[i] > o[i + 1]) i--;
        if (i < 0) break;
        int j = 8; while (o[j] < o[i]) j--;
        int x = o[i]; o[i] = o[j]; o[j] = x;
        for (int a = i + 1, b = 8; a < b; a++, b--) { x = o[a]; o[a] = o[b]; o[b] = x; }
    }
    return s;
}

/* ---------- regrouped evaluation ---------- */
static ll coefj[10][5][5];     /* [r][k][j]: C(k,j) C(N-k,k-j) j! (k-j)!^2 (9-r-2k+j)! */
static uint8_t *pref[10][10];  /* prefix bitsets of term masks: [r][d] */
static i128 ACC;
static void process_tuple(int r, const int *tup, uint32_t mask, uint16_t used) {
    int lo, hi; find_range(r, mask, &lo, &hi);
    if (lo == hi) return;
    int rem[9], L = 0; for (int v = 0; v < 9; v++) if (!(used >> v & 1)) rem[L++] = v;
    int cachek = -1, cacheflag = -1, ns = 0; static int sets[126][4]; static uint16_t sbits[126]; static int sidx[126];
    static int inter[126][126];
    for (int ti = lo; ti < hi; ti++) {
        Term *t = &T[ti]; int k = t->k;
        if (k != cachek || t->flag != cacheflag) {
            ns = 0; int c[4];
            for (int i = 0; i < k; i++) c[i] = i;
            if (k <= L) for (;;) {
                for (int i = 0; i < k; i++) sets[ns][i] = rem[c[i]];
                uint16_t b = 0; for (int i = 0; i < k; i++) b |= 1 << rem[c[i]];
                sbits[ns] = b; sidx[ns] = idx_of(t->flag, tup, r, sets[ns], k); ns++;
                int i = k - 1; while (i >= 0 && c[i] == L - k + i) i--;
                if (i < 0) break;
                c[i]++; for (int j = i + 1; j < k; j++) c[j] = c[j - 1] + 1;
            }
            for (int a = 0; a < ns; a++) for (int b = 0; b < ns; b++) inter[a][b] = __builtin_popcount(sbits[a] & sbits[b]);
            cachek = k; cacheflag = t->flag;
        }
        i128 S = 0;
        for (int a = 0; a < ns; a++) {
            ll part[5] = {0, 0, 0, 0, 0};
            for (int b = 0; b < ns; b++) part[inter[a][b]] += t->q[sidx[b]];
            i128 inner = 0;
            for (int j = 0; j <= k; j++) inner += (i128)coefj[r][k][j] * part[j];
            S += (i128)t->q[sidx[a]] * inner;
        }
        ACC += (i128)t->w * S;
    }
}
static void rec_tuple(int r, int d, int *tup, uint32_t m, uint16_t used) {
    if (d == r) { process_tuple(r, tup, m, used); return; }
    for (int v = 0; v < 9; v++) {
        if (used >> v & 1) continue;
        uint32_t nm = m;
        for (int i = 0; i < d; i++) if (ADJ[v] >> tup[i] & 1) nm |= 1u << bitpos(d, i);
        if (!(pref[r][d + 1][nm >> 3] >> (nm & 7) & 1)) continue;
        tup[d] = v; rec_tuple(r, d + 1, tup, nm, used | 1 << v);
    }
}
static void local_tuples(int t, int d, int *tup, uint16_t used, const ll *pw) {
    if (d == t) {
        uint16_t J = 0x1ff & ~used; for (int a = 0; a < t; a++) J &= ADJ[tup[a]];
        int cn[9], c = 0; for (int v = 0; v < 9; v++) if (J >> v & 1) cn[c++] = v;
        for (uint32_t sub = 0; sub < (1u << c); sub++) {
            int k = __builtin_popcount(sub); if (k > 8 - t) continue;
            int x[9], s = 0; for (int i = 0; i < c; i++) if (sub >> i & 1) x[s++] = cn[i];
            ACC += (i128)binom(HOST - t, k) * fact(k) * fact(9 - t - k) * pw[local_type(x, k)];
        }
        return;
    }
    for (int v = 0; v < 9; v++) {
        if (used >> v & 1) continue;
        int ok = 1; for (int a = 0; a < d; a++) if (ADJ[v] >> tup[a] & 1) ok = 0;
        if (!ok) continue;
        tup[d] = v; local_tuples(t, d + 1, tup, used | 1 << v, pw);
    }
}
static i128 fast_cpart(void) {     /* pool 2c, regrouped: pool 2's sum on the complemented adjacency with weights wc */
    uint16_t save[9]; memcpy(save, ADJ, sizeof ADJ);
    for (int v = 0; v < 9; v++) ADJ[v] = (uint16_t)(0x1ff & ~save[v] & ~(1u << v));
    ACC = 0; int tup[9]; local_tuples(2, 0, tup, 0, poolc2);
    memcpy(ADJ, save, sizeof ADJ);
    return ACC;
}
static i128 fast_orientation(void) {
    ACC = 0; int tup[9];
    for (int r = 0; r <= 9; r++) if (used_r[r]) rec_tuple(r, 0, tup, 0, 0);
    for (int t = 2; t <= 3 && !NOLOCAL; t++) local_tuples(t, 0, tup, 0, pool[t]);
    if (HASDEG) {                           /* DEG, regrouped: 8! orderings start at v, 7! d with o1 a neighbour, 6! d(d-1) */
        i128 D = 0;
        for (int v = 0; v < 9; v++) {
            ll d = __builtin_popcount(ADJ[v]);
            D += (i128)(DEGA + DEGB - 1) * (HOST - 1) * 5040 * d - (i128)(HOST - 1) * (HOST - 2) * 720 * d * (d - 1)
                 - (i128)DEGA * DEGB * 40320;
        }
        ACC += (i128)DEGL * D;
    }
    if (NCAP) ACC += cap_fast();
    return ACC;
}

/* ---------- driver ---------- */
static void print128(i128 x) {
    char buf[64]; int n = 0, neg = x < 0; unsigned __int128 u = neg ? -(unsigned __int128)x : (unsigned __int128)x;
    do { buf[n++] = '0' + (int)(u % 10); u /= 10; } while (u);
    if (neg) putchar('-');
    while (n) putchar(buf[--n]);
}
static int window_ok(void) {   /* no regular induced subgraph on FAM_LO..FAM_HI vertices (eq6: exactly six) */
    for (uint32_t s = 0; s < 512; s++) {
        int pc = __builtin_popcount(s);
        if (pc < FAM_LO || pc > FAM_HI) continue;
        int d0 = -1, reg = 1;
        for (int v = 0; v < 9 && reg; v++) if (s >> v & 1) { int d = __builtin_popcount(ADJ[v] & s); if (d0 < 0) d0 = d; else if (d != d0) reg = 0; }
        if (reg) return 0;
    }
    if (FAM_K5) for (uint32_t s = 0; s < 512; s++) {      /* eq656: no K5 */
        if (__builtin_popcount(s) != 5) continue;
        int k = 1; for (int v = 0; v < 9 && k; v++) if (s >> v & 1) if (__builtin_popcount(ADJ[v] & s) != 4) k = 0;
        if (k) return 0;
    }
    return 1;
}
int main(int argc, char **argv) {
    int literal = 0, maskin = 0; const char *cert = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--literal")) literal = 1;
        else if (!strcmp(argv[i], "--mask")) maskin = 1;
        else cert = argv[i];
    }
    if (!cert) die("usage: score9 [--literal] [--mask] cert.txt < windows (graph6, n = 9; or decimal masks with --mask)");
    const char *fam = getenv("CG9_FAMILY");
    if (fam && *fam) {
        if (!strcmp(fam, "eq6")) { FAM_LO = 6; FAM_HI = 6; }
        else if (!strcmp(fam, "ge6")) { FAM_LO = 6; FAM_HI = 9; }
        else if (!strcmp(fam, "ge7")) { FAM_LO = 7; FAM_HI = 9; NOLOCAL = 1; }
        else if (!strcmp(fam, "ge8")) { FAM_LO = 8; FAM_HI = 9; NOLOCAL = 1; }
        else if (!strcmp(fam, "eq7")) { FAM_LO = 7; FAM_HI = 7; NOLOCAL = 1; }   /* 2026-12-19 */
        else if (!strcmp(fam, "ge5")) { FAM_LO = 5; FAM_HI = 9; NOLOCAL = 1; }   /* 2026-12-21: an induced C4 is allowed */
        else if (!strcmp(fam, "eq5")) { FAM_LO = 5; FAM_HI = 5; NOLOCAL = 1; }   /* in J, so no local types for k = 5 */
        else if (!strcmp(fam, "eq656")) { FAM_LO = 6; FAM_HI = 6; FAM_K5 = 1; ONE = 1; }   /* 2026-12-20 */
        else if (!strcmp(fam, "ge656")) { FAM_LO = 6; FAM_HI = 9; FAM_K5 = 1; ONE = 1; }   /* 2026-12-22: ge6(5,6) */
        else die("CG9_FAMILY must be eq6, ge6, ge7, ge8, eq7, ge5, eq5, eq656 or ge656");
    }
    const char *one = getenv("CG9_ONEORIENT");
    if (one && !strcmp(one, "1")) ONE = 1;
    if (ONE && NOLOCAL) die("one-orientation mode with a no-local family is not supported");
    read_cert(cert); build_tables();
    if (NOLOCAL) for (int t = 2; t <= 3; t++) for (int j = 0; j < poollen[t]; j++)
        if (pool[t][j]) die("family ge7 / ge8: every pool weight must be 0 (no local types / J list for it)");
    for (int i = 0; i < NT; i++) used_r[T[i].r] = 1;
    for (int r = 0; r <= 9; r++) {
        if (!used_r[r]) continue;
        for (int d = 0; d <= r; d++) { size_t nb = (1u << (d * (d - 1) / 2)) / 8 + 1; pref[r][d] = calloc(nb, 1); }
        for (int i = 0; i < NT; i++) if (T[i].r == r)
            for (int d = 0; d <= r; d++) { uint32_t p = T[i].mask & ((1u << (d * (d - 1) / 2)) - 1); pref[r][d][p >> 3] |= 1 << (p & 7); }
        for (int k = 1; k <= 4; k++) for (int j = 0; j <= k; j++) {
            int rest = 9 - r - 2 * k + j;
            coefj[r][k][j] = rest < 0 ? 0 : binom(k, j) * binom(HOST - r - k, k - j) * fact(j) * fact(k - j) * fact(k - j) * fact(rest);
        }
    }
    fprintf(stderr, "score9: host %d, %d terms, pools %d/%d, mode %s, forbidden regular orders %d..%d%s%s%s\n", HOST, NT,
            poollen[2], poollen[3], literal ? "literal" : "regrouped", FAM_LO, FAM_HI, NOLOCAL ? ", no local terms" : "",
            FAM_K5 ? ", no K5" : "", ONE ? ", ONE orientation (+ pool 2c)" : "");
    char line[256]; long ln = 0;
    while (fgets(line, sizeof line, stdin)) {
        ln++;
        uint64_t m = 0;
        if (maskin) m = strtoull(line, NULL, 10);
        else {
            if (line[0] != 'H') die("graph6 input must have n = 9");
            /* graph6 bit k (pairs (0,1), (0,2), (1,2), (0,3), ...) is bit 5 - k%6 of character k/6; pair (i,j),
               i < j, is k = j(j-1)/2 + i, the README's bit for j > i */
            for (int k = 0; k < 36; k++) {
                int x = line[1 + k / 6] - 63; if (x < 0 || x > 63) die("bad graph6");
                if (x >> (5 - k % 6) & 1) m |= (uint64_t)1 << k;
            }
        }
        if (m >> 36) die("mask out of range");
        i128 s[2];
        if (ONE) {                 /* one orientation: s[0] = squares + pools 2/3 + deg, s[1] = pool 2c */
            memset(ADJ, 0, sizeof ADJ);
            for (int i = 1; i < 9; i++) for (int j = 0; j < i; j++) if (m >> bitpos(i, j) & 1) { ADJ[i] |= 1 << j; ADJ[j] |= 1 << i; }
            if (!window_ok()) die("window has a forbidden induced subgraph (see CG9_FAMILY; eq656: a regular six or a K5)");
            CPART = 0; s[0] = literal ? literal_orientation() : fast_orientation();
            CPART = 1; s[1] = literal ? literal_orientation() : fast_cpart(); CPART = 0;
            printf("%ld ", ln); print128(s[0] + s[1]); putchar(' '); print128(s[0]); putchar(' '); print128(s[1]); putchar('\n');
            fflush(stdout);
            continue;
        }
        for (int o = 0; o < 2; o++) {
            memset(ADJ, 0, sizeof ADJ);
            for (int i = 1; i < 9; i++) for (int j = 0; j < i; j++) if ((m >> bitpos(i, j) & 1) ^ o) { ADJ[i] |= 1 << j; ADJ[j] |= 1 << i; }
            if (!window_ok()) die("window has a forbidden regular induced subgraph (see CG9_FAMILY; eq6: a six)");
            s[o] = literal ? literal_orientation() : fast_orientation();
        }
        printf("%ld ", ln); print128(s[0] + s[1]); putchar(' '); print128(s[0]); putchar(' '); print128(s[1]); putchar('\n');
        fflush(stdout);
    }
    return 0;
}
