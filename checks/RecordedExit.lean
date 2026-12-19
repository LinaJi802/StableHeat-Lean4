import checks.IncrementOvershoot
import checks.StoppedRiseMoments

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]
open Growth.SourceStop

lemma stopped_or_final (hi : IntegralOn R.toNoise (bare R d μ) 3 I) (s t r : ℝ) :
    ∀ᵐ w ∂P, waitRise I s t r w = 1 ∨ r ≤ |rise I s t (waitRise I s t r w) w| := by
  filter_upwards [size_right hi s t] with w hw
  rcases le_total (first (sizeRise I s t) r w) (↑(1:ℝ) : WithTop ℝ) with h|h
  · exact Or.inr (boundary hw h)
  left
  rw [waitRise,← WithTop.coe_eq_coe,clipped_val,min_eq_right h]

lemma price_simple {q : ℝ} (hr : 0 < r) (hb : |x| ≤ r + d) (hd : 8*d ≤ r)
    (hq : 0 ≤ q) :
    x^2 - q ≤ (17/8)*r*|x| := by
  nlinarith only [hq,abs_nonneg x,sq_abs x,
    mul_le_mul_of_nonneg_right (show |x| ≤ (17/8)*r by linarith only [hr,hb,hd]) (abs_nonneg x)]

lemma price_sharpen {q : ℝ} (hr : 0 < r) (hb : |x| ≤ r + d) (hd : 8*d ≤ r)
    (hq : 0 ≤ q) (hp : r^2 ≤ q ∨ r ≤ |x|) :
    x^2 - q + r^2 ≤ (17/8)*r*|x| := by
  have hx := mul_le_mul_of_nonneg_right (show |x| ≤ (9/8)*r by linarith only [hb,hd]) (abs_nonneg x)
  have he := mul_nonneg hr.le (abs_nonneg x)
  rw [← sq_abs x]
  rcases hp with h|h
  · nlinarith only [hx,h,he]
  nlinarith only [hq,hx,mul_le_mul_of_nonneg_left h hr.le]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.stopped_or_final
#print axioms Manuscript.Mesh.price_simple
#print axioms Manuscript.Mesh.price_sharpen

