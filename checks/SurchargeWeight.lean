import checks.RatioEnvelope
import checks.LinearSurcharge

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem linear_surcharge_mean (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : Data V) (hw : Data W) (h : ∀ y, V y ≤ W y)
    (he : D = spread V f g) (hD : 0 < D)
    (hc : ∀ y, W y ^ (a-1) - V y ^ (a-1) ≤ C) :
    Integrable (linearSurcharge a D V W f g) (marks a) ∧
    (∫ q, linearSurcharge a D V W f g q ∂marks a) =
      PiD D V f g (differenceWeight a V W f g) ∧
    PiD D V f g (differenceWeight a V W f g) ≤ C := by
  have hm : Measurable (linearSurcharge a D V W f g) := by
    have h₁ := hv.meas
    have h₂ := hw.meas
    have h₃ := S.high.meas
    have h₄ := S.low.meas
    unfold linearSurcharge diffExp bg dx base offset root
    fun_prop
  have hn : ∀ᵐ q ∂marks a,
      surcharge a D V W f g q ∈ Icc 0 (linearSurcharge a D V W f g q) := by
    filter_upwards [ordered_marks S a] with q hq
    exact extra_major hD (dx_nn S ha hv hq.1)
      (mul_le_mul_of_nonneg_right (h q.1) (root_nonneg a (S.low.nn q.1))) hq.2.le
  have hh := difference_range S ha hv h hc
  have hb : ∀ᵐ y ∂volume,
      (∫ z, linearSurcharge a D V W f g (y,z) ∂nu a) ≤ C/D*excess V f g y := by
    filter_upwards [S.order,hh] with y hy hq
    rw [(linear_surcharge_site S ha hv hw hy D).2]
    have hp : 0 ≤ excess V f g y := mul_nonneg (sub_nonneg.mpr hy) (hv.nn _)
    rw [mul_comm (excess ..),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq.2 hp) hD.le
  obtain ⟨hj,heq⟩ := excess_int S hv
  have hi : Integrable (linearSurcharge a D V W f g) (marks a) := by
    rw [marks,integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨S.order.mono fun _ hy => (linear_surcharge_site S ha hv hw hy D).1,
      (hj.const_mul (C/D)).mono'
        hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hn,hb] with y hy hy'
    have hu := hy.mono fun _ h' => h'.1.trans h'.2
    rw [integral_congr_ae (hu.mono fun _ hz => Real.norm_of_nonneg hz),
      Real.norm_of_nonneg (integral_nonneg_of_ae hu)]
    exact hy'
  have e : (∫ q, linearSurcharge a D V W f g q ∂marks a) =
      PiD D V f g (differenceWeight a V W f g) := by
    rw [marks,integral_prod _ hi,PiD,← integral_div]
    exact integral_congr_ae (S.order.mono fun _ hy => (linear_surcharge_site S ha hv hw hy D).2)
  refine ⟨hi,e,?_⟩
  rw [← e,marks,integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (hj.const_mul (C/D)) hb).trans_eq ?_
  rw [integral_const_mul,heq,← he,div_mul_cancel₀ _ hD.ne']

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.linear_surcharge_mean

