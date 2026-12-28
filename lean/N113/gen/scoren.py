#!/usr/bin/env python3
"""scoren.py HOST BITS OUT.lean -- NineScore.lean (and Fv_compl of NineCompl.lean) for another number of vertices HOST: weights L, L / C(HOST-8, 1), L / C(HOST-7, 2) for tails that
share 0, 1, 2 vertices, entries of the vectors at most 2^BITS. Namespace N113.Nine<HOST>."""
import sys, math
N, B, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]; c1, c2 = N - 8, math.comb(N - 7, 2); L = math.lcm(c1, c2); a, b, c = L, L // c1, L // c2; K = 1 << B
tot = 6 * c + 6 * a + 24 * b; bound = 126 * tot * 32 * K * K; print(f'weights {a} {b} {c}; a row {tot}; middle digit at most 2^{math.log2(bound):.2f}'); assert bound <= 2 ** 62 - 2
t = open('N113/NineScore.lean').read()
def rep(x, y, n=1):
    global t
    assert t.count(x) == n, (t.count(x), x); t = t.replace(x, y)
rep('import N113.Rep\nimport N113.NineLabel\nimport N113.NineRows\nimport N113.NineCounting\n', 'import N113.NineCompl\n'); rep('Host 17: weights 45, 5, 1 for tails that share 0, 1, 2 vertices.', f'Host {N}: weights {a}, {b}, {c} for tails that share 0, 1, 2 vertices. Written by `gen/scoren.py`.')
rep('    Nat.add (Nat.add (Nat.add (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul y2 y2))\n', f'    Nat.add (Nat.mul {c} (Nat.add (Nat.add (Nat.mul y0 y0) (Nat.mul y1 y1)) (Nat.mul y2 y2)))\n'); rep('Nat.mul 10 (', f'Nat.mul {2 * b} ('); rep('Nat.mul 88', f'Nat.mul {2 * (a - c)}')
rep('if j = 0 then 45 else if j = 1 then 5 else 1', f'if j = 0 then {a} else if j = 1 then {b} else {c}'); rep('at most `2^20`', f'at most `2^{B}`'); rep('have s := sum_sc_nonneg', 'have s := Nine.sum_sc_nonneg'); rep('(powersetCard_nonempty.2', '(Finset.powersetCard_nonempty.2', 0); rep('(L := 45)', f'(L := {L})'); rep('On 17 vertices'.replace('On', 'graph on'), f'graph on {N} vertices')
t = t.replace('1048576', str(K)).replace('396', str(tot)).replace('w17', f'w{N}').replace('Fin 17', f'Fin {N}').replace('(N := 17)', f'(N := {N})').replace('namespace N113.Nine\n', f'namespace N113.Nine{N}\n\nopen N113.Nine hiding vecL vecR quad rootSum all check Good okLeaf okTree okLeaf_spec okTree_get okTree_spec vecC vecC_inv vecR_eq ent Fv Fv_eq w17 Wt sc_image sc_rows quad_eq all_eq rep score_neg exists_window\n').replace('end N113.Nine\n', '')
s = open('N113/NineCompl.lean').read(); i = s.index('theorem Fv_compl'); t += s[i:s.index('end N113.Nine')].replace('theorem Fv_compl', 'omit [DecidableEq V] in\ntheorem Fv_compl') + f'end N113.Nine{N}\n'
open(out, 'w').write(t)
