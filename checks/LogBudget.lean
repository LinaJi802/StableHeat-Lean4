import checks.HalfBudget

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Integrable logarithmic observations from control of their exponential.
The bounds are stated as expectations of nonnegative quantities. -/
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {I : Ω → ℝ}

lemma budget_cap (hm : AEMeasurable I P) (hn : 0 ≤ᵐ[P] I) (hb : 0 ≤ b)
    (h : (∫⁻ w, ENNReal.ofReal (I w) ∂P) ≤ ENNReal.ofReal b) : Budget P I b := by
  have hi : Integrable I P := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩
  refine ⟨hn,hi,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  exact h

lemma log_line (hx : 1 ≤ x) (t : ℝ) : log x ≤ t + x / exp t := by
  have h := log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le hx) (exp_pos t))
  rw [log_div (zero_lt_one.trans_le hx).ne' (exp_pos _).ne',log_exp] at h
  linarith

theorem log_budget [IsProbabilityMeasure P] (hn : ∀ᵐ w ∂P, 1 ≤ I w)
    (hi : Budget P I (C * exp t)) :
    Budget P (fun w => log (I w)) (C + t) := by
  have h₁ := integrable_const (μ := P) t
  have h₂ := hi.int.div_const (exp t)
  have h₃ : Integrable (fun w => log (I w)) P :=
    (h₁.add h₂).mono' hi.int.aemeasurable.log.aestronglyMeasurable
      (hn.mono fun _ h => (Real.norm_of_nonneg (log_nonneg h)).le.trans (log_line h t))
  refine ⟨hn.mono fun _ h => log_nonneg h,h₃,?_⟩
  refine (integral_mono_ae h₃ (h₁.add h₂) (hn.mono fun _ h => log_line h t)).trans ?_
  rw [integral_add' h₁ h₂,integral_div,integral_const,probReal_univ,one_smul,add_comm]
  exact add_le_add ((div_le_iff₀ (exp_pos t)).mpr hi.le) le_rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.budget_cap
#print axioms StableHeat.Growth.Sampling.log_line
#print axioms StableHeat.Growth.Sampling.log_budget

