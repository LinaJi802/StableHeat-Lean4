import checks.FullTally

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

lemma age_monotone (hh : 0 < h) (ht : 0 ≤ t) : StrictMono (age h t) := by
  intro s r hsr
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (neg_lt_neg hsr)) (by positivity : 0 < t+h)) _

lemma age_deriv (h t v : ℝ) : HasDerivAt (age h t) (t+h-age h t v) v := by
  have hu := (((hasDerivAt_id' v).neg.exp).const_mul (t+h)).const_sub (t+h)
  convert hu using 1 <;> simp [age]
  rfl

lemma span_endpoints (hh : 0 < h) (ht : 0 ≤ t) :
    0 ≤ spanTime h t ∧ age h t 0 = 0 ∧ age h t (spanTime h t) = t := by
  refine ⟨Real.log_nonneg ((one_le_div hh).mpr (le_add_of_nonneg_left ht)),
    by simp [age],?_⟩
  rw [age,exp_neg,spanTime,exp_log (by positivity),inv_div,
    mul_div_cancel₀ _ (show t+h ≠ 0 by positivity)]
  ring

theorem age_substitution (hh : 0 < h) (ht : 0 ≤ t) (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioc (0:ℝ) t, F s) =
    ∫⁻ v in Ioc (0:ℝ) (spanTime h t), ENNReal.ofReal (t+h-age h t v) * F (age h t v) := by
  obtain ⟨hl,h0,h1⟩ := span_endpoints hh ht
  have hm := (age_monotone hh ht).monotone.monotoneOn (s := Icc (0:ℝ) (spanTime h t))
  have hc : ContinuousOn (age h t) (Icc 0 (spanTime h t)) := (show Continuous (age h t) from
    continuous_iff_continuousAt.mpr fun s => (age_deriv h t s).continuousAt).continuousOn
  have he := ContinuousOn.image_Icc_of_monotoneOn hl hc hm
  rw [h0,h1] at he
  have hu := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
    (f' := fun v => t+h-age h t v) (fun v _ => (age_deriv h t v).hasDerivWithinAt) hm F
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rwa [he] at hu

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.age_monotone
#print axioms StableHeat.Growth.Sampling.age_deriv
#print axioms StableHeat.Growth.Sampling.span_endpoints
#print axioms StableHeat.Growth.Sampling.age_substitution

