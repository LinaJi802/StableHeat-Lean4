import checks.FractionOfGap
import checks.RatioEnvelope

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {A E : ℝ → ℝ}

def corrected (a r x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  potential a r x y * portion a f g y

theorem linear_mean (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (hD : 0 < D) (hA : Measurable A) (hAn : ∀ y, 0 ≤ A y)
    (hVA : Data (fun y => infiniteTest a r x y*A y)) :
    let V := infiniteTest a r x
    weighted a r V f g A (linearCost D) =
      PiD D V f g (fun y => corrected a r x f g y * A y) := by
  have hv := infinite_data ha hr x
  have he := linear_weighted S ha hv hD hA hAn hVA
  dsimp only
  rw [weighted_eq he]
  have h₁ : (fun y => corrected a r x f g y * A y) =
      fun y => potential a r x y * (portion a f g y * A y) := by
    funext y
    rw [corrected,mul_assoc]
  rw [h₁,← weighted_pi_eq ha hr]
  refine congrArg (r*·) (integral_congr_ae ?_)
  filter_upwards [S.order] with y hy
  rw [linear_sites S ha hv D hy]
  ring

theorem linear_price (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hr : 0 < r) (hD : 0 < D) (x) :
    let V := infiniteTest a r x
    regular a V f g (linearCost D) ∧
    full a r V f g (linearCost D) = PiD D V f g (corrected a r x f g) ∧
    PiD D V f g (corrected a r x f g) ≤ PiD D V f g (potential a r x) := by
  have hv := infinite_data ha hr x
  have hi := linear_weighted S ha hv hD (measurable_const (a := (1:ℝ)))
    (fun _ => zero_le_one) (by simpa only [mul_one] using hv)
  have he := linear_mean S ha hr hD (x := x) (measurable_const (a := (1:ℝ)))
    (fun _ => zero_le_one) (by simpa only [mul_one] using hv)
  have hh : regular a (infiniteTest a r x) f g (linearCost D) :=
    hi.congr (ae_of_all _ fun q => one_mul _)
  simp only [weighted,scaledField,one_mul,mul_one] at he
  refine ⟨hh,he,?_⟩
  change full a r (infiniteTest a r x) f g (linearCost D) = PiD D _ _ _ _ at he
  rw [← he,hh.eq,← pi_eq ha hr]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae hh.sites (psi_int S ha hv D) ?_) hr.le
  filter_upwards [S.order] with y hy
  simp only [bySite,field,linearCost]
  rw [(first ha (bg_nn S hv a y) _).2]
  exact mixed ha.1 (S.low.nn y) hy (hv.nn y) hD

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.linear_mean
#print axioms StableHeat.Growth.Sampling.linear_price

