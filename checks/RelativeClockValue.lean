import checks.TiltInClock
import checks.EndpointTests

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

lemma quotient_as_test {b δ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hd : 0 < δ) (hr : 0 < r) (t x μ) :
    quotientValue a b δ t r x μ =
      exp (-eval μ (zoom a r x (fun q => enlarged a b δ t q - StableHeat.F a q))) := by
  have he : zoom a r x (fun q => enlarged a b δ t q - StableHeat.F a q) =
      moving a b δ t r x - infiniteTest a r x := by
    funext y
    rw [Pi.sub_apply,moving,zoom,zoom,mul_sub];rfl
  rw [he,quotientValue,moving,eval,eval,eval,
    integral_sub' (zoom_data (enlarged_data ha hb hd t) hr a x).toBB.integrable
      (infinite_data ha hr x).toBB.integrable]

def clockQuotient (Y : Path Ω) (a b δ h t u x v : ℝ) (w : Ω) : ℝ :=
  exp (-eval (Y (age h t v) w) (zoom a (t+h-age h t v) x
    (fun q => enlarged a b δ (u-v) q - StableHeat.F a q)))

omit m in
lemma clockQuotient_eq {b δ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hd : 0 < δ) (hh : 0 < h) (ht : 0 ≤ t)
    (hv : v ≤ u) (Y : Path Ω) (x) :
    clockQuotient Y a b δ h t u x v =
      relativeNow Y (cone a (t+h) x) (stream a (t+h) (age h t u) x b δ) (age h t v) := by
  funext w
  rw [clockQuotient,← quotient_as_test ha hb hd (clock_gap hh ht v),relativeNow,
    Pi.div_apply,Pi.div_apply,currentExp,currentExp,stream_at ha hh ht hb.le hd hv,
    quotientValue,transform,transform,neg_sub,← exp_sub]
  rw [show ∀ (A B : ℝ), -A - -B = B-A by intros; ring]
  rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.quotient_as_test
#print axioms StableHeat.Growth.Sampling.Quadratic.clockQuotient_eq

