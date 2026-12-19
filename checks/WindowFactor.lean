import checks.ClockIntegral

/-! Formula (4.16). The inequalities hold simultaneously and all
constants are chosen before the parameter b. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma survival_deriv (hc : 0 < C) (hb : 0 < b) (ht : 0 < t) (a) :
    HasDerivAt (survival a C b) (-(lossRate a C b t)*survival a C b t) t := by
  have he : survival a C b =ᶠ[𝓝 t] fun y => exp (-(primitive a C b y)) := by
    filter_upwards [lt_mem_nhds ht] with y hy
    rw [survival_eq hc hb hy.le,primitive,
      rpow_def_of_pos (zero_lt_one.trans_le (denom_ge hc hb hy.le a))]
    ring_nf
  rw [he.eq_of_nhds,mul_comm]
  exact (primitive_deriv hc hb ht.le a).neg.exp.congr_of_eventuallyEq he

theorem gs (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hd : 0 < δ)
    (hc : 0 < C) :
    ∃ c > 0, ∃ K > 0, ∀ b > exp 1,
      (∀ t ≥ 0, survival a C b t = (1+C*b^(1/p a)*(exp t-1))^(-(p a*(8/9)))) ∧
      c * b^(-(8/9:ℝ)) * (log b)^(-(p a*(8/9))) ≤ survival a C b (period δ b) ∧
      IntegrableOn (survival a C b) (Ioc 0 (period δ b)) ∧
      (∫ t in Ioc 0 (period δ b), survival a C b t) ≤ K*b^(-(8/9:ℝ)) := by
  refine ⟨(1+C*spreadTime δ⁻¹)^(-exponent a),by unfold spreadTime; positivity,
    |timeCap a C|+1,by positivity,fun b hb => ?_⟩
  have hv := (exp_pos _).trans hb
  have hl := ((lt_log_iff_exp_lt hv).mpr hb).le
  obtain ⟨hi,he⟩ := survival_upper ha hp hc hv (period_pos hd hl).le
  exact ⟨fun _ ht => survival_eq hc hv ht _,survival_lower ha hd hc hv hl,hi,
    he.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (rpow_pos_of_pos hv _).le)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.survival_deriv
#print axioms StableHeat.Growth.Sampling.gs
