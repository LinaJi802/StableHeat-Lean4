import checks.NormalizedExterior

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def radius (d b : ℝ) := √(12*d)*√(log b)

lemma launch_exponent (hd : 0 < d) (hs : 0 ≤ s) (hu : s ≤ d/4)
    (hl : 0 ≤ log b) (hx : radius d b ≤ |x|) :
    2*log b + -(x^2/(d+2*s)) ≤ -(1/2)*x^2/(s+d) := by
  have he := (sq_le_sq₀ (by unfold radius; positivity) (abs_nonneg x)).mpr hx
  rw [radius,mul_pow,sq_sqrt (by positivity),sq_sqrt hl,sq_abs] at he
  have h₁ : 2*log b ≤ x^2/(6*d) := by
    rw [le_div_iff₀ (by positivity : 0 < 6*d)]
    linarith only [he]
  have h₂ := div_le_div_of_nonneg_left (sq_nonneg x) (by positivity : 0 < d+2*s)
    (by linarith only [hu] : d+2*s ≤ 3*d/2)
  have h₃ := div_le_div_of_nonneg_left (sq_nonneg x) hd (show d ≤ s+d from le_add_of_nonneg_left hs)
  rw [show -(1/2)*x^2/(s+d) = -(1/2)*(x^2/(s+d)) by ring]
  have h₄ : x^2/(6*d) - x^2/(3*d/2) = -(1/2)*(x^2/d) := by field_simp; ring
  linarith only [h₁,h₂,h₃,h₄]

lemma launch_tail (hd : 0 < d) (hs : 0 ≤ s) (hu : s ≤ d/4)
    (hb : 0 < b) (hl : 0 ≤ log b) (hc : 0 ≤ C) (hx : radius d b ≤ |x|) :
    C*b*halo (d+2*s) x ≤ shield (1/2) (1/2) d (C*√(2*d)/b) 0 s x := by
  have ht := add_pos_of_nonneg_of_pos hs hd
  have hm : C/b ≤ C*√(2*d)/b * (s+d)^(-(1/2:ℝ)) := by
    rw [rpow_neg ht.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,le_div_iff₀ (sqrt_pos_of_pos ht),
      div_mul_eq_mul_div,div_le_div_iff_of_pos_right hb]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hc
  rw [shield,sub_zero,halo,
    show C*b=C/b*exp (2*log b) by rw [two_mul,exp_add,exp_log hb]; field_simp,
    mul_assoc,← exp_add]
  exact mul_le_mul hm (exp_le_exp.mpr (launch_exponent hd hs hu hl hx))
    (exp_pos _).le ((by positivity : 0 ≤ C/b).trans hm)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.launch_exponent
#print axioms StableHeat.Growth.Sampling.launch_tail

