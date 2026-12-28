#!/usr/bin/env python3
"""opt46.py --windows WINDOWS.g6 --out DIR [--host 46] [--rank 24] [--bound 1024] [--mu 1e-4] [--seed 1] -- search for integer vectors for N46.
One vector of length RANK for each label (class of 15-bit codes under S4 x S2; code bits as in cert46.py), the same for a label and its
complement, so score(H) = score(complement of H); for the self-complementary root type (P4) the vector is (u(l), u(comp l)), RANK/2 each,
which changes places. Score of a window: over the 70 root sets, sum of wt * dot over ordered pairs of the 6 tails. L-BFGS on
mean(max(0, s + 1)^2) + mu * mean |v|^2 (s in units of the largest weight). Every --check iterations the vectors are rounded (largest entry
BOUND) and scored in exact integers; stops when every window is negative. Log and result (JSON as cert46.py's) in DIR."""
import os, sys, json, argparse, time
os.environ.setdefault('XLA_PYTHON_CLIENT_PREALLOCATE', 'false')
from itertools import permutations, combinations
from math import comb
import numpy as np
ap = argparse.ArgumentParser(); ap.add_argument('--windows', required=True); ap.add_argument('--out', required=True); ap.add_argument('--host', type=int, default=46)
ap.add_argument('--rank', type=int, default=24); ap.add_argument('--bound', type=int, default=1024); ap.add_argument('--mu', type=float, default=1e-4)
ap.add_argument('--init', default='', help='forms .json of bm8.py or a saved y_*.npy'); ap.add_argument('--seed', type=int, default=1); ap.add_argument('--iters', type=int, default=20000); ap.add_argument('--check', type=int, default=100); a = ap.parse_args()
assert a.rank % 2 == 0; os.makedirs(a.out, exist_ok=True); tag = f'n{a.host}_r{a.rank}_k{a.bound}_s{a.seed}'
LOG = open(f'{a.out}/opt_{tag}_{time.strftime("%Y%m%d_%H%M%S")}.log', 'w')
def log(m): LOG.write(f'[{time.strftime("%Y-%m-%d %H:%M:%S")}] {m}\n'); LOG.flush()
log('command: ' + ' '.join(sys.argv))
bit = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
C = np.arange(32768); best = C.copy(); prs = [(i, j) for i in range(1, 6) for j in range(i)]
for p in permutations(range(4)):
    for q in ((4, 5), (5, 4)):
        s = p + q; c = np.zeros_like(C)
        for i, j in prs: c |= (C >> bit(s[i], s[j]) & 1) << bit(i, j)
        best = np.minimum(best, c)
reps = np.unique(best); idx = np.searchsorted(reps, best); NL = len(reps); compl = idx[32767 - reps]
root = lambda c: min(sum((c >> bit(p[i], p[j]) & 1) << bit(i, j) for i in range(1, 4) for j in range(i)) for p in permutations(range(4)))
rl = {c: root(c) for c in range(64)}; block = np.array([rl[int(r) & 63] for r in reps]); cb = block[compl]
rep = np.where(block <= cb, np.arange(NL), compl); selfc = block == cb          # selfc: root P4
def windows():
    for s in open(a.windows):
        s = s.strip(); b = ''.join(format(ord(x) - 63, '06b') for x in s[1:]); m = np.zeros((8, 8), np.int64); k = 0
        for j in range(1, 8):
            for i in range(j): m[i, j] = m[j, i] = int(b[k]); k += 1
        yield m
W = np.array(list(windows())); NW = len(W); lab = np.zeros((NW, 70, 6), np.int32); w = [comb(a.host - 8 + j, j) for j in range(3)]
L = w[2] if w[2] % w[1] == 0 else w[1] * w[2]; wt = [L // x for x in w]
TP = list(combinations(range(4), 2)); M = np.array([[wt[len(set(x) & set(y))] for y in TP] for x in TP], np.int64)
for ri, R in enumerate(combinations(range(8), 4)):
    rest = [v for v in range(8) if v not in R]
    for t, (x, y) in enumerate(TP):
        s = R + (rest[x], rest[y]); c = np.zeros(NW, np.int64)
        for i, j in prs: c |= W[:, s[i], s[j]] << bit(i, j)
        lab[:, ri, t] = idx[c]
import jax; jax.config.update('jax_enable_x64', True); import jax.numpy as jnp
import scipy.sparse as sp; from jax.experimental import sparse as jsp
pw, pk, pv = [], [], []                       # score = sum of A[window, pair] * dot(pair) over the pairs of labels that occur
for x in range(6):
    for z in range(6):
        u, v = np.minimum(lab[:, :, x], lab[:, :, z]), np.maximum(lab[:, :, x], lab[:, :, z])
        pw.append(np.repeat(np.arange(NW), 70)); pk.append((u.astype(np.int64) * NL + v).ravel()); pv.append(np.full(NW * 70, M[x, z] / L))
key, inv = np.unique(np.concatenate(pk), return_inverse=True); PU, PV = jnp.array(key // NL), jnp.array(key % NL)
Asp = sp.csr_matrix((np.concatenate(pv), (np.concatenate(pw), inv)), shape=(NW, len(key))); log(f'{len(key)} pairs of labels, {Asp.nnz} terms')
Aj = jsp.BCOO.from_scipy_sparse(Asp.tocoo()); del pw, pk, pv, inv
h = a.rank // 2; SC = jnp.array(selfc)[:, None]; RP = jnp.array(rep); CP = jnp.array(compl)
def table(y):
    Y = y.reshape(NL, a.rank)
    return jnp.where(SC, jnp.concatenate([Y[:, :h], Y[CP, :h]], 1), Y[RP])
def scores(V, A=Aj): return A @ jnp.sum(V[PU] * V[PV], 1)
@jax.jit
def vg_(y, A):
    def f(y):
        V = table(y); return jnp.mean(jnp.maximum(scores(V, A) + 1, 0) ** 2) + a.mu * jnp.mean(jnp.sum(V * V, 1))
    return jax.value_and_grad(f)(y)
vg = lambda y: vg_(y, Aj)
tab = jax.jit(table)
def exact(V, K):
    Z = np.rint(V * (K / np.abs(V).max())).astype(np.int64); g = Z @ Z.T; tot = np.zeros(NW, np.int64)
    assert 70 * int(M.sum()) * a.rank * K * K < 2 ** 62
    for x in range(6):
        for y in range(6): tot += M[x, y] * g[lab[:, :, x], lab[:, :, y]].sum(1)
    return Z, tot
y0 = np.random.default_rng(a.seed).standard_normal((NL, a.rank)) * 0.1
if a.init:                                    # bm8.py forms (rank <= RANK/2 per root type) or a state saved here
    if a.init.endswith('.npy'): y0 = np.load(a.init).reshape(NL, a.rank)
    else:
        rev = lambda c: int(format(c, '015b')[::-1], 2); F = np.zeros((NL, h0 := a.rank // 2))
        for b in json.load(open(a.init)):
            if b['root'] == 4: l = idx[[rev(c) for c in b['flags']]]; q = np.array(b['forms'], float).T / 1e6; F[l, :q.shape[1]] = q
        y0 = np.concatenate([F, F[compl]], 1)
y = jnp.array(y0.ravel()); f, g = vg(y); S = []; t0 = time.time()
log(f'{NW} windows, {NL} labels, {len(set(block))} root types, weights {wt}, loss {float(f):.4g}')
for it in range(1, a.iters + 1):
    q = g; al = []
    for s_, y_, rho in reversed(S): c = rho * jnp.dot(s_, q); q = q - c * y_; al.append(c)
    q = q * (jnp.dot(S[-1][0], S[-1][1]) / jnp.dot(S[-1][1], S[-1][1]) if S else 1 / max(1.0, float(jnp.linalg.norm(g))))
    for (s_, y_, rho), c in zip(S, reversed(al)): q = q + s_ * (c - rho * jnp.dot(y_, q))
    d = -q; sl = float(jnp.dot(g, d))
    if sl >= 0: d = -g; sl = float(jnp.dot(g, d)); S = []
    st = 1.0
    for _ in range(40):
        yn = y + st * d; fn, gn = vg(yn)
        if float(fn) <= float(f) + 1e-4 * st * sl: break
        st /= 2
    sv, yv = yn - y, gn - g; r = float(jnp.dot(sv, yv))
    if r > 1e-14: S.append((sv, yv, 1 / r)); S = S[-20:]
    y, f, g = yn, fn, gn
    if it % a.check == 0:
        V = np.asarray(tab(y)); s = np.asarray(scores(jnp.array(V))); np.save(f'{a.out}/y_{tag}.npy', np.asarray(y)); ch = ''
        for K in (4 * a.bound, a.bound):      # the last one decides; a rounding too fine for 64-bit integers is left out
            if K > a.bound and 70 * int(M.sum()) * a.rank * K * K >= 2 ** 62: continue
            Z, t = exact(V, K); ch += f'; rounded to {K}: max {t.max()}, >= 0 {(t >= 0).sum()}'
        log(f'iter {it}: loss {float(f):.5g}, mean |v|^2 {(V * V).sum(1).mean():.4g}, largest entry {np.abs(V).max():.4g}, float: worst {s.max():.4g}, '
            f'median {np.median(s):.4g}, >= 0 {(s >= 0).sum()}{ch}; {time.time() - t0:.0f}s')
        if t.max() < 0:
            json.dump({'host': a.host, 'wt': wt, 'idx': idx.tolist(), 'vec': Z.tolist(), 'block': block.tolist(), 'max': int(t.max())}, open(f'{a.out}/vec_{tag}.json', 'w'))
            log(f'CERTIFICATE (integer): vec_{tag}.json'); break
else: log('no integer certificate within the iteration limit'); sys.exit(2)
