import StableHeat.Account.Know
import StableHeat.Jump.Power

/-! Every accumulated intensity has finite expectation at fixed regularization. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}

variable {F G : SpaceTime} {K B R₁ : Ω × ℝ → ℝ}


def ceiling (a δ C : ℝ) := 16 * δ⁻¹ ^ a * C^a
def equity (u v : Density Ω) (w : Ω × ℝ) := total (u w.2 w.1) - total (v w.2 w.1)

lemma slope_bd (hd : 0 < δ) (hx : 0 ≤ x) : slope δ x ≤ δ⁻¹ := by
  rw [slope,← one_div]
  exact (div_le_div_of_nonneg_right (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (gap_pos hd hx).le).trans (one_div_le_one_div_of_le hd (gap_ge hx _))

lemma Scene.intensity_bd (h : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b)
    (hd : 0 < δ) (hV : Data V) (hv : ∀ y, V y ≤ C) :
    intensityAt a b δ V f g ≤ ceiling a δ C * (total f - total g) := by
  have hp := zero_lt_one.trans ha.1
  have hc := (hV.nn 0).trans (hv 0)
  have hk := (slope_pos hd (h.nn hV)).le
  have ht := slope_bd hd (h.nn hV)
  rw [total,total,← integral_sub h.high.int h.low.int,← integral_const_mul]
  refine integral_mono_ae (h.budget ha hV hb hk) ((h.high.int.sub h.low.int).const_mul _) ?_
  filter_upwards [h.order] with y hy
  have hx := offset_nn hp (h.low.nn _) hy (hV.nn y)
  have he := sub_nonneg.mpr (root_order hp (h.low.nn _) hy)
  have hj := Jump.coeff_order ha.1 (h.low.nn y) hy
  rw [Jump.coeff,abs_of_nonneg he] at hj
  refine (price_bd ha hb hk (mul_nonneg (hV.nn y) (root_nonneg a (h.low.nn y))) hx).trans ?_
  rw [mul_rpow hk hx,offset,mul_rpow (hV.nn _) he,← mul_assoc,← mul_assoc,ceiling]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hk ht hp.le)
    (by norm_num)) (rpow_le_rpow (hV.nn _) (hv _) hp.le) (rpow_nonneg (hV.nn _) _)
    (by positivity)) hj (rpow_nonneg he _) (by positivity)

namespace Twin

omit [IsProbabilityMeasure P] in
lemma equity_eq (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (ht : t ≤ 1) :
    ∀ᵐ w ∂clock P s t, equity u u' w = capital X Y w.2 w.1 := by
  filter_upwards [(H.high.shrink ht).slices hs,(H.low.shrink ht).slices hs] with w hu hv
  exact congrArg₂ (· - ·) hu.total hv.total

omit [IsProbabilityMeasure P] in
lemma equity_past (H : Twin N μ η X Y u u') : Past ℱ (equity u u') := by
  have hm {v : Density Ω} (hv : Predictable ℱ v) :
      Measurable[pred ℱ] (fun w : ℝ × Ω => total (v w.1 w.2)) := by
    let _ := pred ℱ
    exact Heat.param_integral (h := fun (w : ℝ × Ω) y => v w.1 w.2 y) hv
  exact (hm H.high.predictable).sub (hm H.low.predictable)

lemma equity_int (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (ht : t ≤ 1) :
    Integrable (equity u u') (clock P s t) :=
  ((H.high.shrink ht).total_integrable hs).sub ((H.low.shrink ht).total_integrable hs)

omit [IsProbabilityMeasure P] in
lemma equity_nn (H : Twin N μ η X Y u u') (hs : 0 ≤ s) (ht : t ≤ 1) :
    0 ≤ᵐ[clock P s t] equity u u' := by
  filter_upwards [H.equity_eq hs ht,clock_event H.order s t,clock_time P s t] with w he ho hw
  rw [he]; exact sub_nonneg.mpr (mass_le (ho _ (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hw))))

lemma meter (H : Twin N μ η X Y u u') (hF : Absorbs a T F)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (hT : t ≤ T) (hb : Mode b) (hd : 0 < δ) :
    Meter P ℱ s t (cost a b δ F u u') := by
  have hp := pred_cost a b δ hF.1 H.high.predictable H.low.predictable
  have hn : 0 ≤ᵐ[clock P s t] cost a b δ F u u' := by
    filter_upwards [H.scene hs ht,clock_time P s t] with w hw hr
    exact hw.intensity_nn (hF.data (Icc_subset_Icc hs hT (Ioc_subset_Icc_self hr))) hb hd H.ha
  obtain ⟨C,hc,hC⟩ := hF.bound
  refine ⟨hst,hp,hn,((H.equity_int hs ht).const_mul (ceiling a δ C)).mono'
    hp.meas.aestronglyMeasurable ?_⟩
  filter_upwards [hn,H.scene hs ht,clock_time P s t] with w hh hw hr
  have hx := Icc_subset_Icc hs hT (Ioc_subset_Icc_self hr)
  rw [Real.norm_eq_abs,abs_of_nonneg hh]
  exact hw.intensity_bd H.ha hb hd (hF.data hx) (hC _ hx)

end Twin
end StableHeat.Growth
