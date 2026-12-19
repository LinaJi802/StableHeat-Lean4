import checks.TerminalSuppression

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}
variable {β : ℝ}


open SPDE

/-- Omit a test's extra killing on any measurable subset of the two tails.
The constant is uniform over both the background and the omitted time set. -/
theorem distant_terminal (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < β) (μ : SPDE.State) :
    ∃ C > 0, ∀ {ε h r : ℝ} {f g : ℝ → ℝ} {S : Set ℝ}, ε ∈ Ioc (0:ℝ) 1 → ε ≤ h →
      Gaussian β 1 f → Data g → 0 ≤ r → MeasurableSet S → S ⊆ farTimes h r →
      let w := withTest a h g f
      let V := omitOn S (testedRate a ε g) (testedRate a ε w)
      ∃ v, FromZero K V v ∧ ∀ T ≥ ε, ∀ x,
        (modifiedTerminal μ a ε T x v - terminal μ a ε T x w) ∈ Icc 0 (C * logBound a r) := by
  obtain ⟨M⟩ := model ha
  obtain ⟨D,hD,hd⟩ := remove_on_times ha hb
  let B := D * (1 + (θ a)⁻¹)
  let U := M.edge * mass μ
  have hB : 0 ≤ B := mul_nonneg hD.le (by have := (theta_range ha).1; positivity)
  have hU : 0 ≤ U := mul_nonneg M.edge_pos.le (mass_nn μ)
  refine ⟨B * exp B * U + 1,by positivity,?_⟩
  intro ε h r f g S he hh hf hg hr hs hf'
  have hp := he.1.trans_le hh
  have J : Local a (max 1 (1/β)) 1 h (test a h f) :=
    local_test hb (le_max_left ..) (le_max_right ..) hf.1 zero_le_one hf.2 hp
  obtain ⟨v,hv,hc⟩ := (hd he.1 hh zero_le_one hf hg S hs).2
  refine ⟨v,hv,fun T ht x => ?_⟩
  have ht' := he.1.trans_le ht
  have h₁ := modified_bounds ha he.1 ht' (hg.add J.hg) hv (hc T ht') μ x
  have h₂ := price_for_distant_times ha hp hr
    (show Ioc 0 T ∩ S ⊆ farTimes h r from inter_subset_right.trans hf')
  have h₃ : D * (1:ℝ)^(a-1) * (∫ s in Ioc 0 T ∩ S, scalePrice a h s) ∈
      Icc 0 (B * logBound a r) := by
    rw [one_rpow,mul_one]
    exact ⟨mul_nonneg hD.le h₂.1,(mul_le_mul_of_nonneg_left h₂.2 hD.le).trans_eq
      (mul_assoc _ _ _).symm⟩
  have hr' := logBound_range ha hr
  have h₄ := modified_error (M.terminal_upper he ht (hg.add J.hg) μ x) h₁ hB h₃
    (Ioc_subset_Icc_self hr')
  exact ⟨h₄.1,h₄.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr'.1.le)⟩

end StableHeat.Mix

#print axioms StableHeat.Mix.distant_terminal

