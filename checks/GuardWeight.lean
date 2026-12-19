import checks.GuardCore

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The weighted test and its square are bounded, including at infinity
where the negative exponent of the profile cannot be discarded. -/

lemma gamma_turn (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) : 19/10 < a := by
  rw [p,div_lt_iff₀ (sub_pos.mpr ha.1)] at hp
  linarith

lemma bell_weight (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (y) :
    (StableHeat.F a y)^(1/p a-1) * bell y ≤ ((γ a)^p a)^(1/p a-1) := by
  have hg := gamma_pos ha
  have h₁ : 1/p a - 1 ≤ 0 := by rw [p_recip]; linarith only [ha.2]
  have h₂ : -1/2 ≤ 1/p a - 1 := by rw [p_recip]; linarith only [gamma_turn ha hp]
  have hv := rpow_le_rpow_of_nonpos (by positivity)
    ((spectral.1 a ha).lower_bound y) h₁
  refine (mul_le_mul_of_nonneg_right hv (bell_data.nn y)).trans ?_
  rw [mul_rpow (by positivity) (by positivity),← exp_mul,bell,mul_assoc,← exp_add]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (by linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg y)]))

lemma guard_weight (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hc : 0 ≤ C) :
    Data (powerTest a (guardTest a C)) := by
  obtain ⟨D,hd⟩ := roof ha
  have hD := hd.1
  have hn (y) : 0 ≤ powerTest a (guardTest a C) y :=
    mul_nonneg (rpow_nonneg ((spectral.1 a ha).positive _).le _) ((guard_data ha hc).nn _)
  refine ⟨BB.of_nonneg (C := (1+C*D)*((γ a)^p a)^(1/p a-1)) ?_ hn ?_,hn⟩
  · exact (((Both.F_bb ha).meas.pow_const _).mul (guard_data ha hc).meas)
  intro y
  have hF := (spectral.1 a ha).positive y
  exact (mul_le_mul_of_nonneg_left (guard_upper hd hc y)
    (rpow_nonneg hF.le (1/p a-1))).trans (by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bell_weight ha hp y) (by positivity))

lemma guard_square (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hc : 0 ≤ C) :
    Data (powerTest a (fun y => (guardTest a C y)^2)) := by
  have hh := guard_weight ha hp hc
  have h := guard_data ha hc
  have hn (y) : 0 ≤ powerTest a (fun y => (guardTest a C y)^2) y :=
    mul_nonneg (rpow_nonneg ((spectral.1 a ha).positive _).le _) (sq_nonneg _)
  obtain ⟨K,hK⟩ := hh.bound
  obtain ⟨L,hL⟩ := h.bound
  refine ⟨⟨((Both.F_bb ha).meas.pow_const _).mul (h.meas.pow_const _),K*L,fun y => ?_⟩,hn⟩
  have hm := mul_le_mul (hK y) (hL y) (abs_nonneg _)
    ((abs_nonneg _).trans (hK y))
  rw [← abs_mul,powerTest] at hm
  simpa only [powerTest,pow_two,mul_assoc] using hm

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.bell_weight
#print axioms StableHeat.Growth.Sampling.guard_weight
#print axioms StableHeat.Growth.Sampling.guard_square

