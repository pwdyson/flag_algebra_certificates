#!/usr/bin/env python3
"""ninerows.py OUTDIR -- writes NineWords.lean (every order of a flag is a product of the five transpositions) and NineRows.lean (the 126 root sets with their six tails)."""
import sys, itertools
gens = [(0, 1), (1, 2), (2, 3), (3, 4), (5, 6)]; T = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
def g(k): p = list(range(7)); a, b = gens[k]; p[a], p[b] = b, a; return tuple(p)
seen = {tuple(range(7)): []}; todo = [tuple(range(7))]
for p in todo:                                  # product w.g : x -> w(g x)
    for k in range(5):
        q = tuple(p[x] for x in g(k))
        if q not in seen: seen[q] = seen[p] + [k]; todo.append(q)
assert len(seen) == 240
open(f'{sys.argv[1]}/NineWords.lean', 'w').write(f'''import N113.NineFlag

/-! Every order of a flag that keeps the roots together is a product of the five transpositions. Written by `gen/ninerows.py`. -/

namespace N113.Nine

open Finset

def words : List (List (Fin 5)) := {list(seen.values())}

set_option maxRecDepth 100000

set_option synthInstance.maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4000 in
/-- Position by position: a list of all 5,040 orders needs too much memory. -/
theorem words_places : ∀ a : Fin 5, ∀ b : Fin 5, b ≠ a → ∀ c : Fin 5, c ≠ a → c ≠ b → ∀ d : Fin 5, d ≠ a → d ≠ b → d ≠ c →
    ∀ f : Fin 5, f ≠ a → f ≠ b → f ≠ c → f ≠ d → ∀ u : Fin 2, ∃ w ∈ words,
      ((w.map gen).prod 0).val = a.val ∧ ((w.map gen).prod 1).val = b.val ∧ ((w.map gen).prod 2).val = c.val ∧ ((w.map gen).prod 3).val = d.val ∧
      ((w.map gen).prod 4).val = f.val ∧ ((w.map gen).prod 5).val = 5 + u.val ∧ ((w.map gen).prod 6).val = 6 - u.val := by
  decide +kernel

theorem words_all (p : Equiv.Perm (Fin 7)) (h : ∀ i, (p i).val < 5 ↔ i.val < 5) : ∃ w ∈ words, p = (w.map gen).prod := by
  have ne : ∀ i j : Fin 7, i ≠ j → (p i).val ≠ (p j).val := fun i j hij e => hij (p.injective (Fin.ext e))
  have r : ∀ i : Fin 7, i.val < 5 → (p i).val < 5 := fun i hi => (h i).2 hi
  have t5 : ¬ (p 5).val < 5 := fun q => absurd ((h 5).1 q) (by decide)
  have t6 : ¬ (p 6).val < 5 := fun q => absurd ((h 6).1 q) (by decide)
  have n56 := ne 5 6 (by decide)
  have b5 := (p 5).isLt
  have b6 := (p 6).isLt
  obtain ⟨w, hw, e0, e1, e2, e3, e4, e5, e6⟩ := words_places ⟨p 0, r 0 (by decide)⟩ ⟨p 1, r 1 (by decide)⟩ (by simpa using ne 1 0 (by decide))
    ⟨p 2, r 2 (by decide)⟩ (by simpa using ne 2 0 (by decide)) (by simpa using ne 2 1 (by decide))
    ⟨p 3, r 3 (by decide)⟩ (by simpa using ne 3 0 (by decide)) (by simpa using ne 3 1 (by decide)) (by simpa using ne 3 2 (by decide))
    ⟨p 4, r 4 (by decide)⟩ (by simpa using ne 4 0 (by decide)) (by simpa using ne 4 1 (by decide)) (by simpa using ne 4 2 (by decide))
    (by simpa using ne 4 3 (by decide)) ⟨(p 5).val - 5, by omega⟩
  dsimp only at e0 e1 e2 e3 e4 e5 e6
  refine ⟨w, hw, Equiv.ext fun i => Fin.ext ?_⟩
  fin_cases i
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm
  · exact e3.symm
  · exact e4.symm
  · change (p 5).val = ((w.map gen).prod 5).val; omega
  · change (p 6).val = ((w.map gen).prod 6).val; omega

variable {{V : Type*}}

/-- `e` lists the root set `R` and the tail `P`. -/
structure Lists (e : Fin 7 → V) (R P : Finset V) : Prop where
  inj : Function.Injective e
  root : ∀ x, x ∈ R ↔ ∃ i : Fin 7, i.val < 5 ∧ e i = x
  tail : ∀ x, x ∈ P ↔ ∃ i : Fin 7, ¬ i.val < 5 ∧ e i = x

/-- A function of codes that the five moves do not change is a function of the root set and the tail. -/
theorem Lists.code_eq {{α : Type*}} {{f : ℕ → α}} (inv : ∀ c < 2 ^ 21, ∀ k, f (mv k c % 2 ^ 21) = f c) (G : SimpleGraph V) {{e e' : Fin 7 → V}}
    {{R P : Finset V}} (h : Lists e R P) (h' : Lists e' R P) : f (code G e') = f (code G e) := by
  have ex : ∀ i, ∃ j, e j = e' i ∧ (j.val < 5 ↔ i.val < 5) := fun i => by
    by_cases hi : i.val < 5
    · obtain ⟨j, hj, e1⟩ := (h.root _).1 ((h'.root _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, e1, by simp [hi, hj]⟩
    · obtain ⟨j, hj, e1⟩ := (h.tail _).1 ((h'.tail _).2 ⟨i, hi, rfl⟩)
      exact ⟨j, e1, by simp [hi, hj]⟩
  choose p h1 h2 using ex
  have pinj : Function.Injective p := fun a b hab => h'.inj (by rw [← h1 a, ← h1 b, hab])
  let q : Equiv.Perm (Fin 7) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 pinj)
  have : e' = e ∘ q := funext fun i => (h1 i).symm
  obtain ⟨w, -, hw⟩ := words_all q h2
  rw [this, hw]
  exact order_of_inv inv G w e

end N113.Nine
''')
rows, sch = [], []
for R in itertools.combinations(range(9), 5):
    r = list(R) + [u for u in range(9) if u not in R]; rows.append(r); gs = []
    for a, b in itertools.combinations(range(5, 9), 2):
        f = r[:5] + [r[a], r[b]]; gs.append(sum(1 << 21 * (35 - T(f[i], f[j])) + T(i, j) for i in range(7) for j in range(i)))
    sch.append('⟨' + ', '.join(hex(x) for x in gs) + '⟩')
open(f'{sys.argv[1]}/NineRows.lean', 'w').write(f'''import N113.NinePick
import N113.NineWords
import N46.Coverage

/-!
# The 126 root sets of a window on nine vertices, with their tails

`code_flag`: one multiplication gives the code of a flag of the window. Written by `gen/ninerows.py`.
-/

namespace N113.Nine

open Finset
open N46 (tri nbit nbit_le Rec HoldsN)

set_option maxRecDepth 100000

/-- The root sets with their complements: five roots, then the four others. -/
def rows : List (List (Fin 9)) := {rows}

/-- The multipliers of the rows. -/
def sched : List Rec := [
  ''' + ',\n  '.join(sch) + ''']

def ta (k : Fin 6) : ℕ := ([5, 5, 5, 6, 6, 7] : List ℕ).getD k 0
def tb (k : Fin 6) : ℕ := ([6, 7, 8, 7, 8, 8] : List ℕ).getD k 0

/-- Flag number `k` of a row: its five roots and two of the others. -/
def flag (r : List (Fin 9)) (k : Fin 6) (i : Fin 7) : Fin 9 :=
  r.getD (if i.val < 5 then i.val else if i.val = 5 then ta k else tb k) 0

def place9 (r : List (Fin 9)) (k : Fin 6) (j : ℕ) : ℕ := tri (flag r k (hi j)) (flag r k (lo j))

def recOf (r : List (Fin 9)) : Rec :=
  ⟨gather (place9 r 0), gather (place9 r 1), gather (place9 r 2), gather (place9 r 3), gather (place9 r 4), gather (place9 r 5)⟩

theorem sched_eq : sched = rows.map recOf := by
  have : ∀ x y : Rec, x.g0 = y.g0 ∧ x.g1 = y.g1 ∧ x.g2 = y.g2 ∧ x.g3 = y.g3 ∧ x.g4 = y.g4 ∧ x.g5 = y.g5 → x = y := by
    rintro ⟨⟩ ⟨⟩ h; simp_all
  refine List.ext_getElem (by decide +kernel) fun i h1 h2 => this _ _ ?_
  revert i
  have : ∀ i : Fin 126, (sched.getD i ⟨0,0,0,0,0,0⟩).g0 = (recOf (rows.getD i [])).g0 ∧
      (sched.getD i ⟨0,0,0,0,0,0⟩).g1 = (recOf (rows.getD i [])).g1 ∧ (sched.getD i ⟨0,0,0,0,0,0⟩).g2 = (recOf (rows.getD i [])).g2 ∧
      (sched.getD i ⟨0,0,0,0,0,0⟩).g3 = (recOf (rows.getD i [])).g3 ∧ (sched.getD i ⟨0,0,0,0,0,0⟩).g4 = (recOf (rows.getD i [])).g4 ∧
      (sched.getD i ⟨0,0,0,0,0,0⟩).g5 = (recOf (rows.getD i [])).g5 := by decide +kernel
  intro i h1 h2
  have l : sched.length = 126 := by decide +kernel
  have l' : rows.length = 126 := by decide +kernel
  have := this ⟨i, l ▸ h1⟩
  simpa only [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ (l' ▸ l ▸ h1 : i < rows.length), List.getElem_map] using this

/-! ## The sets behind the rows -/

def Rset (r : List (Fin 9)) : Finset (Fin 9) := (univ.filter fun i : Fin 7 => i.val < 5).image (flag r 0)
def Pset (r : List (Fin 9)) (k : Fin 6) : Finset (Fin 9) := (univ.filter fun i : Fin 7 => ¬ i.val < 5).image (flag r k)

theorem rows_nodup : (rows.map Rset).Nodup := by decide +kernel
theorem rows_all : (univ : Finset (Fin 9)).powersetCard 5 = (rows.map Rset).toFinset := by decide +kernel
theorem flag_inj : ∀ r ∈ rows, ∀ k, ∀ i j, flag r k i = flag r k j → i = j := by decide +kernel
theorem flag_root : ∀ r ∈ rows, ∀ k, ∀ i : Fin 7, i.val < 5 → flag r k i = flag r 0 i := by decide +kernel
theorem tails_inj : ∀ r ∈ rows, ∀ i j, Pset r i = Pset r j → i = j := by decide +kernel
theorem tails_all : ∀ r ∈ rows, (univ \\ Rset r).powersetCard 2 = univ.image (Pset r) := by decide +kernel
theorem inter_card : ∀ r ∈ rows, ∀ i j, (Pset r i ∩ Pset r j).card = if i = j then 2 else if i.val + j.val = 5 then 0 else 1 := by
  decide +kernel
theorem place_lt : ∀ r ∈ rows, ∀ k, ∀ j < 21, place9 r k j < 36 := by decide +kernel
theorem hi_lo_root : ∀ j < 10, (hi j).val < 5 ∧ (lo j).val < 5 := by decide +kernel

variable {V : Type*}

theorem code_flag {G : SimpleGraph V} {e : Fin 9 → V} {a : ℕ} (h : HoldsN G e a) {r : List (Fin 9)} (hr : r ∈ rows)
    (k : Fin 6) : pick (spread a 36) (gather (place9 r k)) = code G (e ∘ flag r k) := by
  classical
  rw [pick_eq a _ (place_lt r hr k), code]
  refine sum_congr rfl fun j hj => ?_
  have ne : flag r k (hi j) ≠ flag r k (lo j) := fun q => hi_ne_lo j (mem_range.1 hj) (flag_inj r hr k _ _ q)
  have := h _ _ ne
  have le := nbit_le a (place9 r k j)
  congr 1
  unfold place9 at le ⊢
  by_cases q : G.Adj (e (flag r k (hi j))) (e (flag r k (lo j)))
  · rw [this.2 q]; exact (if_pos q).symm
  · have : nbit a (tri (flag r k (hi j)) (flag r k (lo j))) ≠ 1 := fun z => q (this.1 z)
    rw [show nbit a (tri (flag r k (hi j)) (flag r k (lo j))) = 0 by omega]; exact (if_neg q).symm

/-- The six flags of a row have the same root bits. -/
theorem root_eq (G : SimpleGraph V) (e : Fin 9 → V) {r : List (Fin 9)} (hr : r ∈ rows) (k : Fin 6) :
    code G (e ∘ flag r k) % 1024 = code G (e ∘ flag r 0) % 1024 := by
  classical
  have cut : ∀ f : Fin 7 → V, code G f % 2 ^ 10 =
      (∑ j ∈ range 10, (if G.Adj (f (hi j)) (f (lo j)) then 1 else 0) * 2 ^ j) % 2 ^ 10 := fun f => by
    rw [code, ← sum_range_add_sum_Ico _ (by norm_num : 10 ≤ 21), Nat.add_mod,
      (Nat.dvd_iff_mod_eq_zero (m := 2 ^ 10)).1 (dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow 2 (mem_Ico.1 hj).1) _), add_zero, Nat.mod_mod]
  rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, cut, cut]
  refine congrArg (· % 2 ^ 10) (sum_congr rfl fun j hj => ?_)
  obtain ⟨h1, h2⟩ := hi_lo_root j (mem_range.1 hj)
  simp only [Function.comp, flag_root r hr k _ h1, flag_root r hr k _ h2]
  congr

theorem lists_flag {e : Fin 9 → V} (he : Function.Injective e) [DecidableEq V] {r : List (Fin 9)} (hr : r ∈ rows) (k : Fin 6) :
    Lists (e ∘ flag r k) ((Rset r).image e) ((Pset r k).image e) where
  inj := fun i j h => flag_inj r hr k i j (he h)
  root := fun x => by
    simp only [Rset, mem_image, mem_filter, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by rw [flag_root r hr k i hi]⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, by rw [flag_root r hr k i hi]⟩
  tail := fun x => by
    simp only [Pset, mem_image, mem_filter, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨_, ⟨i, hi, rfl⟩, rfl⟩

end N113.Nine
''')
