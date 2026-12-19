import StableHeat.Spectral
import StableHeat.Cert.Kernel
import StableHeat.Cert.Sound

/-!
# The certified critical index

The computation theorems are checked by kernel reduction. The endpoint
comparison is for the variational number built from the point-source limit.
-/
noncomputable section
namespace StableHeat
open Real Set Shooting Cert

theorem shots :
    (∃ S : Shot lower wLo, TableMinus S) ∧ (∃ S : Shot upper wHi, TablePlus S) :=
  ⟨table_minus_of_check certifiedLower,table_plus_of_check certifiedUpper⟩

/-- Proposition 2.14. -/
theorem certificate : 1 < Lambda lower ∧ Lambda upper < 1 := by
  obtain ⟨h₀,h₁,h₂,_⟩ := endpoints
  have hl : lower ∈ Ioo (1:ℝ) 2 := ⟨by linarith,h₁.trans h₂⟩
  have hu : upper ∈ Ioo (1:ℝ) 2 := ⟨by linarith,h₂⟩
  obtain ⟨⟨S,hs⟩,⟨T,ht⟩⟩ := shots
  obtain ⟨G⟩ := Lambda_mode hl
  obtain ⟨H⟩ := Lambda_mode hu
  exact ⟨S.lower_sign (canonical _ hl) G hs.good,
    T.upper_sign (canonical _ hu) H (h₀.trans h₁) ht.good⟩

theorem critical_exists : ∃! c, Crossing Lambda c :=
  crossing_of_signs Lambda_continuous Lambda_strict certificate.1 certificate.2

def critical : ℝ := critical_exists.exists.choose
theorem critical_spec : Crossing Lambda critical := critical_exists.exists.choose_spec

/-- All claims about the deterministic threshold in Theorem 1.2.
The decimal endpoints here are exact rationals, not binary floats. -/
theorem threshold :
    ContinuousOn Lambda (Ioo (1:ℝ) 2) ∧ StrictAntiOn Lambda (Ioo (1:ℝ) 2) ∧
    (∃! c, c ∈ Ioo (1:ℝ) 2 ∧ Lambda c = 1) ∧ Lambda critical = 1 ∧
    1.91668358684080516 < critical ∧ critical < 1.91668358684080517 := by
  have h := critical_spec
  refine ⟨Lambda_continuous,Lambda_strict,⟨critical,⟨h.domain,h.at_c⟩,fun _ hx =>
    h.unique _ hx.1 hx.2⟩,h.at_c,?_,?_⟩
  · exact lt_of_eq_of_lt (by norm_num [lower] : (1.91668358684080516:ℝ) = lower) h.bracket.1
  · exact lt_of_lt_of_eq h.bracket.2 (by norm_num [upper])

lemma critical_regimes {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) :
    (1 ≤ Lambda a ↔ a ≤ critical) ∧ (Lambda a < 1 ↔ critical < a) :=
  ⟨critical_spec.left a ha, critical_spec.right a ha⟩

end StableHeat
