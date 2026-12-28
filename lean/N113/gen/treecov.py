#!/usr/bin/env python3
"""treecov.py OUT.lean -- writes N113/TreeCov.lean: one more vertex for lists of graphs on up to 12 vertices, with a decision tree instead of all 2^n neighbourhoods. The first part is
NineCov.lean for 13 vertices (entries of 72 bits in every list). The new part: the neighbours of the new vertex are decided one by one; after k of them, the first k old vertices and the new
one are a graph on k + 1 vertices, and a regular set of it that counts closes the branch. Run from gluing/lean."""
import sys
T = lambda i, j: i * (i - 1) // 2 + j if i > j else j * (j - 1) // 2 + i
P = sorted((T(i, j), i, j) for i in range(1, 13) for j in range(i))
hi4 = sum(4 * i << 8 * k for k, i, j in P); lo4 = sum(4 * j << 8 * k for k, i, j in P); tt = sum(T(x, y) << 8 * (16 * x + y) for x in range(13) for y in range(13) if x != y)
t = open('N113/NineCov.lean').read()
def rep(x, y):
    global t
    assert x in t, x; t = t.replace(x, y)
a = t.index('/-- The extensions of `a`'); b = t.index('variable {V : Type*}'); t = t[:a] + '@DEFS@\n' + t[b:]
a = t.index('theorem okExt9_spec'); b = t.index('theorem step9'); t = t[:a] + '@TREE@\n' + t[b:]
lines = t.split('\n')
for i, l in enumerate(lines):
    for name, v in (('hi4', hi4), ('lo4', lo4), ('triTab9', tt)):
        if l.startswith(f'def {name} : Nat := 0x'): lines[i] = f'def {name} : Nat := 0x{v:x}'
t = '\n'.join(lines)
a = t.index('/-!'); b = t.index('-/', a); t = t[:a] + '''/-!
# Coverage by decision trees, up to 13 vertices

As `NineCov.lean` with entries of 72 bits. The neighbours of the new vertex are decided one by one: after `k` of them, the first `k` old vertices and the new one are a graph on `k + 1`
vertices, and a regular set of it that counts closes the branch. Written by `gen/treecov.py`.
''' + t[b:]
rep('Nat.mul 36 i)) 68719476735', 'Nat.mul 72 i)) 4722366482869645213695'); rep('(36 bits each)', '(72 bits each)')
rep('k < 36,', 'k < 78,'); rep('tri x y < 36', 'tri x y < 78'); rep('Fin 10', 'Fin 14'); rep('Fin 9', 'Fin 13'); rep('≤ 9', '≤ 13'); rep('< 9', '< 13')
rep('namespace N113.Nine\n', 'namespace N113.Tree\n'); rep('end N113.Nine\n', 'end N113.Tree\n')
rep('(cov : Cov allow sym G n T0 c0)', '(cov : Cov9 allow sym G n T0 c0)')
assert 'entryAt T' not in t and ' 36' not in t.split('def od')[1]
DEFS = '''/-- Decision tree: `j` neighbours still to decide, the first `k` are in the mask `P`; `H` is a list of hints of 80 bits (4 bits: the depth of the leaf), read from the low end;
`cont` gets the hints that are left. -/
def okT (allow : Nat → Nat → Bool) (sym : Bool) (T cnt n a : Nat) : Nat → Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, P, H, cont => force (Nat.add a (Nat.shiftLeft P (pairs n))) (fun c => okHint9 allow sym T cnt (Nat.succ n) c (Nat.shiftRight (Nat.land H 1208925819614629174706175) 4)) &&
      force (Nat.shiftRight H 80) cont
  | j+1, k, P, H, cont => bif Nat.beq (Nat.land H 15) k then
        force (Nat.add (Nat.mod a (Nat.pow 2 (pairs k))) (Nat.shiftLeft P (pairs k))) (fun c =>
          okHint9 allow sym T 0 (Nat.succ k) c (Nat.shiftRight (Nat.land H 1208925819614629174706175) 4)) && force (Nat.shiftRight H 80) cont
      else okT allow sym T cnt n a j (Nat.succ k) P H (fun H' => force (Nat.add P (Nat.pow 2 k)) (fun P' => okT allow sym T cnt n a j (Nat.succ k) P' H' cont))

def okClasses9 (allow : Nat → Nat → Bool) (sym : Bool) (T0 T cnt n : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | s, H :: l => force (entry9 T0 s) (fun a => okT allow sym T cnt n a n 0 0 H (fun _ => true)) && okClasses9 allow sym T0 T cnt n (Nat.succ s) l
'''
TREE = '''/-- The extension of `a` by the mask `m` is settled: by a hint for the whole graph, or by a regular set of the first `k` vertices and the new one. -/
def Good (allow : ℕ → ℕ → Bool) (sym : Bool) (T cnt n a m : ℕ) : Prop :=
  (∃ q, okHint9 allow sym T cnt (n + 1) (a + m * 2 ^ pairs n) q = true) ∨
    ∃ k < n, ∃ q, okHint9 allow sym T 0 (k + 1) (a % 2 ^ pairs k + m % 2 ^ k * 2 ^ pairs k) q = true

theorem okT_spec {T cnt n a : ℕ} : ∀ (j k P H : ℕ) (cont : ℕ → Bool), k + j = n → okT allow sym T cnt n a j k P H cont = true →
    (∀ m < 2 ^ n, m % 2 ^ k = P → Good allow sym T cnt n a m) ∧ ∃ H', cont H' = true := by
  intro j
  induction j with
  | zero =>
    intro k P H cont hk h
    rw [okT, Bool.and_eq_true, force_eq, force_eq] at h
    refine ⟨fun m hm hP => .inl ⟨Nat.shiftRight (Nat.land H 1208925819614629174706175) 4, ?_⟩, _, h.2⟩
    · have e : Nat.add a (Nat.shiftLeft P (pairs n)) = a + m * 2 ^ pairs n := by
        obtain rfl : k = n := by omega
        rw [← hP, Nat.mod_eq_of_lt hm]
        exact congrArg (a + ·) (Nat.shiftLeft_eq _ _)
      rw [← e]; exact h.1
  | succ j ih =>
    intro k P H cont hk h
    rw [okT] at h
    cases z : Nat.beq (Nat.land H 15) k with
    | true =>
      rw [z, cond_true, Bool.and_eq_true, force_eq, force_eq] at h
      refine ⟨fun m hm hP => .inr ⟨k, by omega, Nat.shiftRight (Nat.land H 1208925819614629174706175) 4, ?_⟩, _, h.2⟩
      · have e : Nat.add (Nat.mod a (Nat.pow 2 (pairs k))) (Nat.shiftLeft P (pairs k)) = a % 2 ^ pairs k + m % 2 ^ k * 2 ^ pairs k := by
          rw [hP]; exact congrArg (a % 2 ^ pairs k + ·) (Nat.shiftLeft_eq _ _)
        rw [← e]; exact h.1
    | false =>
      rw [z, cond_false] at h
      obtain ⟨l, H', h'⟩ := ih (k + 1) P H _ (by omega) h
      rw [force_eq] at h'
      obtain ⟨r, last⟩ := ih (k + 1) _ H' cont (by omega) h'
      refine ⟨fun m hm hP => ?_, last⟩
      have s : m % 2 ^ (k + 1) = m % 2 ^ k + 2 ^ k * (m / 2 ^ k % 2) := Nat.mod_pow_succ
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with q | q
      · exact l m hm (by rw [s, q, hP]; simp)
      · exact r m hm (by rw [s, q, hP, Nat.mul_one]; rfl)

def Settled9 (allow : ℕ → ℕ → Bool) (sym : Bool) (T0 T cnt n i : ℕ) : Prop := ∀ m < 2 ^ n, Good allow sym T cnt n (entry9 T0 i) m

theorem okClasses9_spec {T0 T cnt n : ℕ} {l : List ℕ} {s : ℕ} (h : okClasses9 allow sym T0 T cnt n s l = true) :
    ∀ i, s ≤ i → i < s + l.length → Settled9 allow sym T0 T cnt n i := by
  induction l generalizing s with
  | nil => intro i h1 h2; simp at h2; omega
  | cons H l ih =>
    rw [okClasses9, force_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact fun m hm => (okT_spec n 0 0 H _ (by omega) h.1).1 m hm (by simp [Nat.mod_one])
    · exact ih h.2 i h1 (by simp only [List.length_cons] at h2; omega)

/-- A list of vertices and one more: the code with the mask of its neighbours. -/
theorem holds_snoc {G : SimpleGraph V} {n a m : ℕ} (hn : n ≤ 13) (lt : a < 2 ^ pairs n) {e' : Fin n → V} (hold : HoldsN G e' a) {v : V}
    (hm : ∀ x : Fin n, nbit m x = 1 ↔ G.Adj v (e' x)) : HoldsN G (Fin.snoc e' v : Fin (n + 1) → V) (a + m * 2 ^ pairs n) := by
  let f : Fin (n + 1) → V := Fin.snoc e' v
  have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
  have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
  have old : ∀ k < pairs n, nbit (a + m * 2 ^ pairs n) k = nbit a k := fun k hk => by
    unfold nbit; rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ lt, if_pos hk]
  have nw : ∀ x : Fin n, nbit (a + m * 2 ^ pairs n) (tri n x) = 1 ↔ G.Adj v (e' x) := fun x => by
    have : nbit (a + m * 2 ^ pairs n) (tri n x) = nbit m x := by
      unfold nbit
      rw [add_comm, mul_comm, N46.tri_last x.2, Nat.testBit_two_pow_mul_add _ lt, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [this, hm]
  change HoldsN G f _
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
  · intro h; exact absurd rfl h
  · intro _; rw [fc, fl]; exact nw b
  · intro _; rw [fc, fl, N46.tri_comm, G.adj_comm]; exact nw a
  · intro h
    have ne : a ≠ b := fun z => h (congrArg _ z)
    have t : tri a b < pairs n :=
      tri_lt9 ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ a.2 b.2 (by simpa [Fin.ext_iff] using ne)
    rw [fc, fc]
    exact (iff_of_eq (congrArg (· = 1) (old _ t))).trans (hold a b ne)

theorem snoc_injective {n : ℕ} {e' : Fin n → V} (inj : Function.Injective e') {v : V} (new : ∀ x, e' x ≠ v) :
    Function.Injective (Fin.snoc e' v : Fin (n + 1) → V) := by
  let f : Fin (n + 1) → V := Fin.snoc e' v
  have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
  have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
  change Function.Injective f
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun b => ?_) b
  · intro _; rfl
  · rw [fc, fl]; exact fun h => absurd h.symm (new b)
  · rw [fc, fl]; exact fun h => absurd h (new a)
  · rw [fc, fc]; exact fun h => congrArg _ (inj h)

/-- One more vertex, for a list whose first `n` vertices are an entry of the table. -/
theorem step_core9 {G : SimpleGraph V} {n T0 c0 T cnt : ℕ} (hn : n + 1 ≤ 13) (ok : ∀ i < c0, Settled9 allow sym T0 T cnt n i)
    {e : Fin (n + 1) → V} (he : Function.Injective e) (en : Entry9 G T0 c0 fun x : Fin n => e x.castSucc) :
    Bad allow G ∨ Entry9 G T cnt e ∨ (sym = true ∧ Entry9 Gᶜ T cnt e) := by
  classical
  obtain ⟨i, hi, e', inj', ran, lt, hold⟩ := en
  let v := e (Fin.last n)
  have new : ∀ x, e' x ≠ v := fun x h => by
    obtain ⟨y, hy⟩ := (ran v).1 ⟨x, h⟩
    exact (Fin.castSucc_lt_last y).ne (he hy)
  let g : ℕ → ℕ := fun x => if h : x < n then (if G.Adj v (e' ⟨x, h⟩) then 1 else 0) else 0
  have hg : ∀ x, g x < 2 := fun x => by dsimp only [g]; split_ifs <;> omega
  let m := ∑ x ∈ range n, g x * 2 ^ x
  have hm : m < 2 ^ n := N46.digits_lt g hg n
  have nb : ∀ x : Fin n, nbit m x = 1 ↔ G.Adj v (e' x) := fun x => by
    rw [N46.nbit_eq, N46.digit_eq g hg x.2]
    simp [g]
  rcases ok i hi m hm with ⟨q, hq⟩ | ⟨k, hk, q, hq⟩
  · let f : Fin (n + 1) → V := Fin.snoc e' v
    have fc : ∀ x : Fin n, f x.castSucc = e' x := fun x => Fin.snoc_castSucc (α := fun _ => V) v e' x
    have fl : f (Fin.last n) = v := Fin.snoc_last (α := fun _ => V) v e'
    have same : ∀ w, (∃ x, f x = w) ↔ ∃ x, e x = w := by
      intro w
      constructor
      · rintro ⟨x, rfl⟩
        refine Fin.lastCases ⟨Fin.last n, fl.symm⟩ (fun x => ?_) x
        obtain ⟨y, hy⟩ := (ran (e' x)).1 ⟨x, rfl⟩
        exact ⟨y.castSucc, by rw [fc]; exact hy⟩
      · rintro ⟨x, rfl⟩
        refine Fin.lastCases ⟨Fin.last n, fl⟩ (fun x => ?_) x
        obtain ⟨y, hy⟩ := (ran (e x.castSucc)).2 ⟨x, rfl⟩
        exact ⟨y.castSucc, by rw [fc]; exact hy⟩
    have move : ∀ G' : SimpleGraph V, Entry9 G' T cnt f → Entry9 G' T cnt e := fun G' ⟨j, hj, e2, h1, h2, h3, h4⟩ =>
      ⟨j, hj, e2, h1, fun w => (h2 w).trans (same w), h3, h4⟩
    rcases okHint9_spec hn hq (snoc_injective inj' new) (holds_snoc (by omega) lt hold nb) with r | r | ⟨s, r⟩
    · exact .inl r
    · exact .inr (.inl (move _ r))
    · exact .inr (.inr ⟨s, move _ r⟩)
  · let c : Fin k → Fin n := Fin.castLE hk.le
    have hc : Function.Injective c := Fin.castLE_injective hk.le
    have hold' : HoldsN G (e' ∘ c) (entry9 T0 i % 2 ^ pairs k) := fun x y ne => by
      have t : tri x y < pairs k :=
        tri_lt9 ⟨k, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ x.2 y.2 (by simpa [Fin.ext_iff] using ne)
      have z : nbit (entry9 T0 i % 2 ^ pairs k) (tri x y) = nbit (entry9 T0 i) (tri x y) := by
        unfold nbit; rw [Nat.testBit_mod_two_pow]; simp [t]
      rw [z]
      exact hold (c x) (c y) (hc.ne ne)
    have nb' : ∀ x : Fin k, nbit (m % 2 ^ k) x = 1 ↔ G.Adj v ((e' ∘ c) x) := fun x => by
      have z : nbit (m % 2 ^ k) x = nbit m x := by
        unfold nbit; rw [Nat.testBit_mod_two_pow]; simp
      rw [z]
      exact nb (c x)
    rcases okHint9_spec (by omega) hq (snoc_injective (inj'.comp hc) (fun x => new (c x)))
      (holds_snoc (by omega) (Nat.mod_lt _ (Nat.two_pow_pos _)) hold' nb') with r | ⟨j, hj, -⟩ | ⟨-, j, hj, -⟩
    · exact .inl r
    · exact absurd hj (Nat.not_lt_zero j)
    · exact absurd hj (Nat.not_lt_zero j)

theorem Cov9.one (G : SimpleGraph V) {T : ℕ} (h : entry9 T 0 < 2 ^ pairs 1) : Cov9 allow sym G 1 T 1 := fun e he =>
  .inr (.inl ⟨0, by norm_num, e, he, fun _ => Iff.rfl, h, fun x y h => absurd (Subsingleton.elim x y) h⟩)
'''
rep('@DEFS@', DEFS); rep('@TREE@', TREE)
with open(sys.argv[1], 'w') as f: f.write(t)
