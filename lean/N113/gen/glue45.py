#!/usr/bin/env python3
"""glue45.py DATADIR OUTDIR [PER] -- joins the cases of N_6(4,5) = 19 (DATADIR/lean/C*.lean, theorems Rup.c<D>_<a>_<b>[_<xy>]) to the lists of lists45.py. PER: about how many cases in one file.
G45K<D>_<nn>.lean: row<D>_<a> : for every member j of the unavoidable set, Case D (graph a) k (member j). G45Join.lean: All for each D and the upper bound."""
import sys, re, glob, os
data, out = sys.argv[1:3]; PER = int(sys.argv[3]) if len(sys.argv) > 3 else 200
SET = {**{D: ('b7', 7, 7, 11) for D in range(1, 7)}, 7: ('b8', 32, 8, 11), 8: ('b7w', 26, 7, 10), 9: ('b6', 8, 6, 9), 10: ('b5', 4, 5, 8), 11: (None, 1, 1, 7)}   # list, size, vertices, order by which it is unavoidable
NA = dict(zip(range(1, 12), (1, 2, 3, 7, 13, 29, 58, 115, 134, 55, 2)))
where = {}
for f in sorted(glob.glob(data + '/lean/C*.lean')):
    for m in re.finditer(r'glue_case Rup\.c(\d+)_(\d+)_(\d+)(?:_(\d\d))? ', open(f).read()): where.setdefault(tuple(map(int, m.group(1, 2, 3))), {})[m.group(4) or ''] = os.path.basename(f)[:-5]
assert set(where) == {(D, a, b) for D in NA for a in range(1, NA[D] + 1) for b in range(1, SET[D][1] + 1)} and all(set(w) in ({''}, {'00', '01', '10', '11'}) for w in where.values())
w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); files = {D: [] for D in NA}; no = ' := '
for D in NA:
    X, u, k, _ = SET[D]; U = f'G45{X}.U' if X else '0'; step = max(1, PER // u)
    for q, a0 in enumerate(range(1, NA[D] + 1, step)):
        s = ''; imp = set()
        for a in range(a0, min(a0 + step, NA[D] + 1)):
            t = 'lt_zero'
            for b in range(1, u + 1):
                W = where[D, a, b]; imp |= set(W.values()); C = f'Case {D} (Tree.entry9 G45a.cls{D} {a - 1}) {k} (Tree.entry9 {U} {b - 1})'; n = f'k{D}_{a}_{b}'; r = f'Rup.c{D}_{a}_{b}'
                if '' in W: s += f'theorem {n} : {C} := case_of {r} rfl (by decide +kernel)\n'
                else: s += f'theorem {n} : {C} :=\n  case_split rfl {r}_00 {r}_01 {r}_10 {r}_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
                t = f'(lt_succ {t} {n})'
            s += f'theorem row{D}_{a} : ∀ j < {u}, Case {D} (Tree.entry9 G45a.cls{D} {a - 1}) {k} (Tree.entry9 {U} j) :=\n  {t}\n'
        name = f'G45K{D}_{q:02d}'; files[D].append(name)
        w(name, 'import N113.Glue45Up\nimport N113.G45aCls\n' + (f'import N113.G45{X}Cls\n' if X else '') + ''.join(f'import {i}\n' for i in sorted(imp)) + '\n/-! Written by `gen/glue45.py`. -/\n\nnamespace N113.Glue45\n\nset_option maxRecDepth 100000\n\n' + s + '\nend N113.Glue45\n')
s = 'import N113.G45aMain\n' + ''.join(f'import N113.G45{x}Main\n' for x in ('b5', 'b6', 'b7w', 'b7', 'b8')) + ''.join(f'import N113.{n}\n' for D in NA for n in files[D])
s += '\n/-! Written by `gen/glue45.py`. -/\n\nnamespace N113.Glue45\n\nopen Finset RegularCert Tree\n\nset_option maxRecDepth 100000\n\n'
for D in NA:
    X, u, k, _ = SET[D]; t = 'lt_zero'
    for a in range(1, NA[D] + 1): t = f'(lt_succ {t} row{D}_{a})'
    s += f'theorem all{D} : All {D} G45a.cls{D} {NA[D]} {k} {f"G45{X}.U" if X else 0} {u} :=\n  {t}\n'
A = lambda D: f'(side35 (fun _ _ => rfl) (fun H => G45a.s{D} H))'
B = lambda D: f'(side44 (fun _ _ => rfl) (by norm_num) (fun H => G45{SET[D][0]}.s{SET[D][3]} H))' if SET[D][0] else 'side1'
s += '''
open scoped Classical in
/-- **Every graph on 19 vertices has a clique of 4 vertices, an independent set of 5 vertices or a regular induced subgraph on exactly 6 vertices.** -/
theorem upper (G : SimpleGraph (Fin 19)) : ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 5 ∨ HasReg G 6 := by
  by_contra! h
  have hG : Free G := ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨v, -, mx⟩ := exists_max_image (univ : Finset (Fin 19)) (fun w => (univ.filter (G.Adj w)).card) ⟨0, mem_univ _⟩
  have mx : ∀ w, (univ.filter (G.Adj w)).card ≤ (univ.filter (G.Adj v)).card := fun w => mx w (mem_univ _)
  have lt : (univ.filter (G.Adj v)).card < 12 := small hG ''' + A(12) + '''
  have ne := pos hG mx
  obtain ⟨D, dv⟩ : ∃ D, (univ.filter (G.Adj v)).card = D := ⟨_, rfl⟩
  rw [dv] at lt ne
  interval_cases D
  · exact ne rfl
''' + ''.join(f'  · exact glue hG mx dv (m := {18 - D}) rfl {A(D)} {B(D)} all{D}\n' for D in NA) + '\nend N113.Glue45\n\n#print axioms N113.Glue45.upper\n'
w('G45Join', s); print(sum(map(len, files.values())), 'files of cases', len(where), 'cases')
