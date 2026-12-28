import RegularCert.Certificate
import RegularCert.Consequences

/-!
# The two headline results, with what they rest on

Each hypothesis is something this library does not prove:
* `neg`: every window total is negative (computed by `score9` in exact integer arithmetic, over the list of windows from `geng`);
* `caps`: the cap values;
* `ramsey`: a published lower bound for a Ramsey number, as the graph that shows it.
-/

namespace RegularCert

/-- `N_{>=7} <= 90`, and `f(n) - t(n) >= 2` for `90 <= n <= 101`, from a certificate with host order 90. -/
theorem ge7_90 (C : Certificate)
    (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasRegGE H 7 → C.total 90 H < 0)
    (caps : ∀ T ∈ C.caps, ∀ G : SimpleGraph (Fin 90), ¬ HasRegGE G 7 → T.Valid G)
    (ramsey : ∃ G : SimpleGraph (Fin 101), ¬ HasHom G 6) :
    (∀ n ≥ 90, ∀ G : SimpleGraph (Fin n), HasRegGE G 7) ∧ Nge 7 ≤ 90 ∧
      ∀ n, 90 ≤ n → n ≤ 101 → t n + 2 ≤ f n := by
  have bound : ∀ G : SimpleGraph (Fin 90), HasRegGE G 7 := C.hasRegGE (by norm_num) neg caps
  exact ⟨fun n hn => forall_hasRegGE_mono hn bound, Nge_le bound, fun n h1 h2 => two_le_f_sub_t bound ramsey h1 h2⟩

/-- `N_7 <= 163`: every graph on 163 or more vertices has a regular induced subgraph on exactly seven vertices, from a
certificate with host order 163. -/
theorem eq7_163 (C : Certificate)
    (neg : ∀ H : SimpleGraph (Fin 9), ¬ HasReg H 7 → C.total 163 H < 0)
    (caps : ∀ T ∈ C.caps, ∀ G : SimpleGraph (Fin 163), ¬ HasReg G 7 → T.Valid G) :
    ∀ n ≥ 163, ∀ G : SimpleGraph (Fin n), HasReg G 7 := fun _ hn G =>
  (C.hasReg (by norm_num) neg caps (G.comap (Fin.castLEEmb hn))).of_comap _

end RegularCert
