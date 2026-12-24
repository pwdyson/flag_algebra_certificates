/* SPDX-FileCopyrightText: 2026 Paul W. Dyson; SPDX-License-Identifier: GPL-3.0-or-later */
/* overlap36.c -- exact test of the averaging identities of the Engoy note at the real host order n = 36.
 *
 * Fix the roots (r of them); the other N = n - r vertices are 0..N-1. Formula (1) on an ordered sample
 * x_1..x_{2k} of distinct non-root vertices (the later positions do not enter):
 *   f(A) * sum_j C(k,j) C(N-k,k-j) f(B_j),  A = {x_1..x_k},  B_j = {x_{k-j+1}..x_k} u {x_{k+1}..x_{2k-j}}.
 * Claim: the sum over all N!/(N-2k)! ordered 2k-tuples, times C(N,k), equals N!/(N-2k)! * (sum_A f(A))^2.
 * Enumerating all ordered 2k-tuples at N = 36 is too many for k = 3, 4, so f is supported on the subsets of
 * a set U of 12 vertices (f(X) = 0 unless X is inside U): a tuple contributes only if A and the fresh vertices
 * it uses lie in U, and the positions a given j does not use (2k-j+1..2k) are free, counted by the falling
 * factorial (N-2k+j)!/(N-2k)!. Every pair (A, B) of k-subsets of U, every overlap j, occurs; the identity is
 * tested with the true coefficients C(N-k,k-j), N = 36 - r. f pseudo-random in [-100,100] on the set.
 * Formula (2): sum over ordered (8-t)-tuples of sum_k C(n-t,k) 1{x_1..x_k in J} w(A_k) = (n-t)!/(n-8)! *
 * sum_{A in J, |A| <= 8-t} w(A), with J a set of 8 vertices and w pseudo-random.
 * Exact 128-bit integers. Usage: overlap36 n seed   (n = 36 for the real test)
 * Build: cc -std=c11 -O2 -Wall -o overlap36 overlap36.c ; mutant control: -DMUTANT=1 (C(N-k+1, k-j))
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#ifndef MUTANT
#define MUTANT 0
#endif
typedef __int128 i128; typedef long long ll;
static uint64_t seed;
static uint64_t mix(uint64_t x) { x += 0x9e3779b97f4a7c15ULL; x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL; x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL; return x ^ (x >> 31); }
#define U 12
static ll f(int salt, uint32_t set) { return (ll)(mix(seed ^ (uint64_t)salt << 40 ^ set) % 201) - 100; }   /* set inside U */
static ll binom(int a, int b) { if (b < 0 || a < 0 || b > a) return 0; ll r = 1; for (int i = 1; i <= b; i++) r = r * (a - b + i) / i; return r; }
static i128 ffall(int a, int b) { i128 r = 1; for (int i = 0; i < b; i++) r *= a - i; return r; }
static void p128(i128 x) { char b[64]; int c = 0, ng = x < 0; unsigned __int128 u = ng ? -(unsigned __int128)x : (unsigned __int128)x; do b[c++] = '0' + (int)(u % 10), u /= 10; while (u); if (ng) putchar('-'); while (c) putchar(b[--c]); }

static int k_, N_, salt_; static i128 LHS;
static int x[8];
/* fresh positions k+1..2k-j drawn (ordered, distinct, inside U minus used) */
static void fresh(int d, int need, uint32_t used, uint32_t B, int j, ll fA) {
    if (d == need) {
        LHS += (i128)fA * binom(k_, j) * binom(N_ - k_ + MUTANT, k_ - j) * f(salt_, B) * ffall(N_ - 2 * k_ + j, j);
        return;
    }
    for (int v = 0; v < U; v++) if (!(used >> v & 1)) fresh(d + 1, need, used | 1u << v, B | 1u << v, j, fA);
}
static void first(int d, uint32_t used) {   /* x_1..x_k inside U */
    if (d == k_) {
        ll fA = f(salt_, used);
        for (int j = 0; j <= k_; j++) {
            uint32_t S = 0; for (int p = k_ - j; p < k_; p++) S |= 1u << x[p];
            fresh(0, k_ - j, used, S, j, fA);
        }
        return;
    }
    for (int v = 0; v < U; v++) if (!(used >> v & 1)) { x[d] = v; first(d + 1, used | 1u << v); }
}
int main(int argc, char **argv) {
    if (argc != 3) { fprintf(stderr, "usage: overlap36 n seed\n"); return 1; }
    int n = atoi(argv[1]); seed = strtoull(argv[2], NULL, 10);
    const int CR[8] = {7, 5, 4, 3, 2, 1, 0, 0}, CK[8] = {1, 2, 2, 2, 3, 3, 4, 3};
    int fail = 0;
    for (int c = 0; c < 8; c++) {
        k_ = CK[c]; N_ = n - CR[c]; salt_ = c; LHS = 0;
        first(0, 0);
        ll s = 0; for (uint32_t A = 0; A < (1u << U); A++) if (__builtin_popcount(A) == k_) s += f(c, A);
        i128 L = LHS * binom(N_, k_), R = ffall(N_, 2 * k_) * (i128)s * s;
        printf("n %d square r %d k %d (N %d): sum over ordered 2k-tuples x C(N,k) = ", n, CR[c], k_, N_); p128(L);
        printf("; N!/(N-2k)! (sum_A f)^2 = "); p128(R); printf(" %s\n", L == R ? "equal" : "DIFFERENT");
        fail |= L != R;
    }
    for (int t = 2; t <= 3; t++) {   /* J = vertices 0..7 of the n - t non-roots */
        int m = 8 - t; i128 L = 0, R = 0;
        /* ordered m-tuples: the score sums over k the prefix terms; prefix of length k inside J */
        for (int k = 0; k <= m; k++) {
            /* ordered k-tuples inside J, then any completion of the other m - k positions */
            for (uint32_t A = 0; A < 256; A++) if (__builtin_popcount(A) == k)
                L += (i128)binom(n - t, k) * ffall(k, k) * f(100 + t, A) * ffall(n - t - k, m - k);
        }
        for (uint32_t A = 0; A < 256; A++) if (__builtin_popcount(A) <= m) R += f(100 + t, A);
        R *= ffall(n - t, m);
        printf("n %d local t %d: ", n, t); p128(L); printf(" vs "); p128(R); printf(" %s\n", L == R ? "equal" : "DIFFERENT");
        fail |= L != R;
    }
    printf("n %d seed %llu: %s\n", n, (unsigned long long)seed, fail ? "FAIL" : "PASS");
    return fail;
}
