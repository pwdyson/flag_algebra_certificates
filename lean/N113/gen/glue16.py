#!/usr/bin/env python3
"""glue16.py DATADIR OUTDIR [PER] -- joins the cases of N_{>=6}(4,5) = 16 (DATADIR/lean/E*.lean, theorems Rup16.c<D>_<a>_<b>[_<xy>]) to the lists of lists16.py. PER: about how many cases in one file.
G16K<D>_<nn>.lean: row<D>_<a> : for every member j of the unavoidable set, Case D (graph a) k (member j). G16Join.lean: All for each D and the upper bound."""
import sys, re, glob, os
data, out = sys.argv[1:3]; PER = int(sys.argv[3]) if len(sys.argv) > 3 else 200
SET = {**{D: ('b7', 14, 7, 10) for D in range(1, 6)}, 6: ('b7w', 38, 7, 9), 7: ('b6w', 14, 6, 8), 8: ('b6', 30, 6, 7), 9: ('b5', 10, 5, 6), 10: ('b4', 7, 4, 5)}   # list, size, vertices, order by which it is unavoidable
NA = dict(zip(range(1, 11), (1, 2, 3, 7, 13, 29, 57, 108, 114, 32)))
where = {}
for f in sorted(glob.glob(data + '/lean/E*.lean')):
    for m in re.finditer(r'glue16 Rup16\.c(\d+)_(\d+)_(\d+)(?:_(\d\d))? ', open(f).read()): where.setdefault(tuple(map(int, m.group(1, 2, 3))), {})[m.group(4) or ''] = os.path.basename(f)[:-5]
assert set(where) == {(D, a, b) for D in NA for a in range(1, NA[D] + 1) for b in range(1, SET[D][1] + 1)} and all(set(w) in ({''}, {'00', '01', '10', '11'}) for w in where.values())
w = lambda name, s: open(f'{out}/{name}.lean', 'w').write(s); files = {D: [] for D in NA}; no = ' := '
for D in NA:
    X, u, k, _ = SET[D]; U = f'G16{X}.U' if X else '0'; step = max(1, PER // u)
    for q, a0 in enumerate(range(1, NA[D] + 1, step)):
        s = ''; imp = set()
        for a in range(a0, min(a0 + step, NA[D] + 1)):
            t = 'lt_zero'
            for b in range(1, u + 1):
                W = where[D, a, b]; imp |= set(W.values()); C = f'Case {D} (Tree.entry9 G16a.cls{D} {a - 1}) {k} (Tree.entry9 {U} {b - 1})'; n = f'k{D}_{a}_{b}'; r = f'Rup16.c{D}_{a}_{b}'
                if '' in W: s += f'theorem {n} : {C} := case_of {r} rfl (by decide +kernel)\n'
                else: s += f'theorem {n} : {C} :=\n  case_split rfl {r}_00 {r}_01 {r}_10 {r}_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)\n'
                t = f'(lt_succ {t} {n})'
            s += f'theorem row{D}_{a} : ∀ j < {u}, Case {D} (Tree.entry9 G16a.cls{D} {a - 1}) {k} (Tree.entry9 {U} j) :=\n  {t}\n'
        name = f'G16K{D}_{q:02d}'; files[D].append(name)
        w(name, 'import N113.Glue16Up\nimport N113.G16aCls\n' + (f'import N113.G16{X}Cls\n' if X else '') + ''.join(f'import {i}\n' for i in sorted(imp)) + '\n/-! Written by `gen/glue16.py`. -/\n\nnamespace N113.Glue16\n\nset_option maxRecDepth 100000\n\n' + s + '\nend N113.Glue16\n')
s = 'import N113.G16aMain\n' + ''.join(f'import N113.G16{x}Main\n' for x in ('b4', 'b5', 'b6', 'b6w', 'b7w', 'b7')) + ''.join(f'import N113.{n}\n' for D in NA for n in files[D])
s += '\n/-! Written by `gen/glue16.py`. -/\n\nnamespace N113.Glue16\n\nopen Finset RegularCert Tree\n\nset_option maxRecDepth 100000\n\n'
for D in NA:
    X, u, k, _ = SET[D]; t = 'lt_zero'
    for a in range(1, NA[D] + 1): t = f'(lt_succ {t} row{D}_{a})'
    s += f'theorem all{D} : All {D} G16a.cls{D} {NA[D]} {k} {f"G16{X}.U" if X else 0} {u} :=\n  {t}\n'
A = lambda D: f'(side35 (fun _ _ => rfl) (fun H => G16a.s{D} H))'
B = lambda D: f'(side44 (fun _ _ => rfl) (by norm_num) (fun H => G16{SET[D][0]}.s{SET[D][3]} H))' if SET[D][0] else 'side1'
s += '''
open scoped Classical in
/-- **Every graph on 16 vertices has a clique of 4 vertices, an independent set of 5 vertices or a regular induced subgraph on at least 6 vertices.** -/
theorem upper (G : SimpleGraph (Fin 16)) : ¬ G.CliqueFree 4 ∨ ¬ G.IndepSetFree 5 ∨ HasRegGE G 6 := by
  by_contra! h
  have hG : Free G := ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨v, -, mx⟩ := exists_max_image (univ : Finset (Fin 16)) (fun w => (univ.filter (G.Adj w)).card) ⟨0, mem_univ _⟩
  have mx : ∀ w, (univ.filter (G.Adj w)).card ≤ (univ.filter (G.Adj v)).card := fun w => mx w (mem_univ _)
  have lt : (univ.filter (G.Adj v)).card < 11 := small hG ''' + A(11) + '''
  have ne := pos hG mx
  obtain ⟨D, dv⟩ : ∃ D, (univ.filter (G.Adj v)).card = D := ⟨_, rfl⟩
  rw [dv] at lt ne
  interval_cases D
  · exact ne rfl
''' + ''.join(f'  · exact glue hG mx dv (m := {15 - D}) rfl {A(D)} {B(D)} all{D}\n' for D in NA) + '\nend N113.Glue16\n\n#print axioms N113.Glue16.upper\n'
w('G16Join', s); print(sum(map(len, files.values())), 'files of cases', len(where), 'cases')
