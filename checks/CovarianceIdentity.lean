import checks.ClockMarks
import checks.LinearCovariate

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

def covPi (D : ℝ) (V f g A W : ℝ → ℝ) :=
  PiD D V f g (fun y => W y*A y) - PiD D V f g A*PiD D V f g W

def linearJump (a D : ℝ) (V f g A : ℝ → ℝ) (q : ℝ × ℝ) :=
  (A q.1-PiD D V f g A) * (dx a V f g q.1/D*q.2) * (exp (-(bg a V g q.1*q.2))-1)

lemma linearJump_eq (a D V f g A) :
    linearJump a D V f g A =
      (fun q => PiD D V f g A * field a V f g (linearCost D) q) -
        scaledField a V f g A (linearCost D) := by
  funext q
  simp only [linearJump,field,linearCost,levyFirst,scaledField,Pi.sub_apply]
  ring

theorem covariance_identity (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    Integrable (linearJump a D V f g A) (marks a) ∧
    (∫ q, linearJump a D V f g A q ∂dI a r) = -covPi D V f g A (corrected a r x f g) := by
  have hv := infinite_data ha hr x
  obtain ⟨hi,he,_⟩ := linear_price S ha hr hD x
  have hj := linear_weighted S ha hv hD hA hAn hVA
  have hg := linear_mean S ha hr hD hA hAn hVA
  dsimp only
  unfold regular at hi
  rw [linearJump_eq]
  refine ⟨(hi.const_mul _).sub hj,?_⟩
  rw [dI,integral_smul_measure,ENNReal.toReal_ofReal hr.le,smul_eq_mul,
    integral_sub' (hi.const_mul _) hj,integral_const_mul,covPi,← he,← hg]
  unfold full weighted
  ring

theorem covariance_pair (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    covPi D V f g A (potential a r x) - covPi D V f g A (corrected a r x f g) ≤
      p a * PiD D V f g A := by
  have hv := infinite_data ha hr x
  have hm := ratio_nn S hv hD hAn
  have hb := (linear_price S ha hr hD x).2.2
  have hl := linear_mean S ha hr hD hA hAn hVA
  have hn : 0 ≤ weighted a r (infiniteTest a r x) f g A (linearCost D) := by
    refine mul_nonneg hr.le (integral_nonneg_of_ae ?_)
    filter_upwards [ordered_marks S a] with q hq
    have hc := dx_nn S ha hv hq.1
    have ht := bg_nn S hv a q.1
    have hz := hq.2
    exact mul_nonneg (hAn q.1) (mul_nonneg (mul_nonneg (div_nonneg hc hD.le) hz.le)
      (jump_small (mul_nonneg ht hz.le)).1)
  rw [hl] at hn
  dsimp only [covPi]
  linarith only [ratio_power_le S ha hv hD hAn hVA r x,hn,mul_le_mul_of_nonneg_left hb hm]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.linearJump_eq
#print axioms StableHeat.Growth.Sampling.covariance_identity
#print axioms StableHeat.Growth.Sampling.covariance_pair

