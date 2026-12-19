import StableHeat.Heat.Kernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.Differentiation

/-! A Gaussian average is a probability mixture of symmetric interval averages. -/
noncomputable section
namespace StableHeat.Heat.Layer
open Real Set MeasureTheory Filter Topology Metric

def radial (r : ℝ) := r * weight r
def density (r : ℝ) := Form.Z * radial r * (2*r)
def avg (f : ℝ → ℝ) (x r : ℝ) := ⨍ y in closedBall x r, f y
def inner (h x y r : ℝ) :=
  (Ici (dist y x / √h)).indicator (fun s => Form.Z / √h * radial s) r

variable {r h : ℝ} {f : ℝ → ℝ}

lemma radial_nn (hr : 0 ≤ r) : 0 ≤ radial r := mul_nonneg hr (weight_pos _).le
lemma density_nn (hr : 0 ≤ r) : 0 ≤ density r :=
  mul_nonneg (mul_nonneg Form.Z_pos.le (radial_nn hr)) (by positivity)

lemma weight_limit : Tendsto weight atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r^2/2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  change Tendsto (fun r : ℝ => exp (-(r^2)/2)) atTop (𝓝 0)
  simpa only [Function.comp_def,neg_div] using!
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

lemma radial_int (hr : 0 ≤ r) :
    IntegrableOn radial (Ici r) ∧ (∫ s in Ici r, radial s) = weight r := by
  have hd (s : ℝ) (_ : s ∈ Ioi r) : HasDerivAt weight (-radial s) s := by
    simpa only [radial,neg_mul] using weight_deriv s
  have hi := integrableOn_Ioi_deriv_of_nonpos (weight_deriv r).continuousAt.continuousWithinAt
    hd (fun s hs => neg_nonpos.mpr (radial_nn (hr.trans (le_of_lt hs)))) weight_limit
  have he := integral_Ioi_of_hasDerivAt_of_tendsto (weight_deriv r).continuousAt.continuousWithinAt
    hd hi weight_limit
  rw [integral_neg,zero_sub,neg_inj] at he
  rw [integral_Ici_eq_integral_Ioi,integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨by simpa using hi.neg,he⟩

lemma inner_int (hh : 0 < h) (x y) :
    IntegrableOn (inner h x y) (Ici 0) ∧
      (∫ r in Ici 0, inner h x y r) = K h (y-x) := by
  have hs := sqrt_pos_of_pos hh
  have hd : 0 ≤ dist y x / √h := by positivity
  obtain ⟨hi,he⟩ := radial_int hd
  unfold inner
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ici,integral_indicator measurableSet_Ici]
  unfold IntegrableOn
  rw [Measure.restrict_restrict measurableSet_Ici,Ici_inter_Ici,max_eq_left hd,
    integral_const_mul,he,K_scale hh]
  refine ⟨hi.const_mul (Form.Z / √h),?_⟩
  simp only [Real.dist_eq,weight,div_pow,sq_abs]

lemma inner_nn (hh : 0 < h) (x y) (_hr : 0 ≤ r) : 0 ≤ inner h x y r :=
  indicator_nonneg (fun z hz => mul_nonneg (div_pos Form.Z_pos (sqrt_pos_of_pos hh)).le
    (radial_nn ((show 0 ≤ dist y x / √h by positivity).trans hz))) r

lemma layer_integrable (hh : 0 < h) (x) (hm : Measurable f)
    (hi : Integrable (fun y => K h (y-x) * |f y|)) :
    Integrable (fun z : ℝ × ℝ => inner h x z.1 z.2 * f z.1)
      (volume.prod (volume.restrict (Ici 0))) := by
  have hw : Measurable (fun z : ℝ × ℝ => inner h x z.1 z.2) := by
    have e : (fun z : ℝ × ℝ => inner h x z.1 z.2) =
        {z : ℝ × ℝ | dist z.1 x / √h ≤ z.2}.indicator
          (fun z => Form.Z / √h * radial z.2) := by
      ext z; simp [inner,indicator_apply]
    rw [e]
    refine Measurable.indicator ?_ (measurableSet_le (by fun_prop) measurable_snd)
    unfold radial weight; fun_prop
  apply (integrable_prod_iff (hw.mul (hm.comp measurable_fst)).aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun y => (inner_int hh x y).1.mul_const (f y),hi.congr ?_⟩
  refine ae_of_all _ fun y => ?_
  change K h (y-x) * |f y| = ∫ r in Ici 0, ‖inner h x y r * f y‖
  rw [← (inner_int hh x y).2,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ici fun r hr => ?_
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (inner_nn hh x y hr)]

lemma inner_ball (hh : 0 < h) (x) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ y, inner h x y r * f y) = density r * avg f x (√h*r) := by
  have hs := sqrt_pos_of_pos hh
  have e : (fun y => inner h x y r * f y) =
      (closedBall x (√h*r)).indicator (fun y => Form.Z / √h * radial r * f y) := by
    ext y
    have hm : r ∈ Ici (dist y x / √h) ↔ y ∈ closedBall x (√h*r) := by
      rw [mem_Ici,div_le_iff₀ hs,Metric.mem_closedBall,mul_comm r (√h)]
    by_cases hy : y ∈ closedBall x (√h*r)
    · rw [inner,indicator_of_mem (hm.mpr hy),indicator_of_mem hy]
    · rw [inner,indicator_of_notMem (mt hm.mp hy),zero_mul,indicator_of_notMem hy]
  rw [e,integral_indicator measurableSet_closedBall,integral_const_mul,density,
    avg,setAverage_eq,volume_real_closedBall (mul_pos hs hr).le,smul_eq_mul]
  field_simp

theorem mixture (hh : 0 < h) (x) (hm : Measurable f)
    (hi : Integrable (fun y => K h (y-x) * |f y|)) :
    (∫ y, K h (y-x) * f y) = ∫ r in Ioi 0, density r * avg f x (√h*r) := by
  have e := integral_integral_swap (f := fun y r => inner h x y r * f y)
    (layer_integrable hh x hm hi)
  rw [integral_Ici_eq_integral_Ioi (f := fun r => ∫ y, inner h x y r * f y)] at e
  refine Eq.trans ?_ (e.trans (setIntegral_congr_fun measurableSet_Ioi (fun _ hr => inner_ball hh x hr f)))
  exact integral_congr_ae <| ae_of_all _ fun y => by
    dsimp only
    rw [integral_mul_const,(inner_int hh x y).2]

lemma density_total : (∫ r in Ioi 0, density r) = 1 := by
  have hi : Integrable (fun y => K 1 (y-0) * |(1:ℝ)|) := by
    simpa using K_integrable zero_lt_one 0
  have e := mixture (f := fun _ => 1) zero_lt_one 0 measurable_const hi
  simp only [mul_one,K_mass zero_lt_one] at e
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) e.symm
  intro r hr
  have h : 0 < r := hr
  simp only [avg,setAverage_eq,setIntegral_const,smul_eq_mul,mul_one,sqrt_one,one_mul,
    volume_real_closedBall h.le,inv_mul_cancel₀ (show 2*r ≠ 0 by positivity)]

lemma density_int : IntegrableOn density (Ioi 0) :=
  Integrable.of_integral_ne_zero (density_total.trans_ne one_ne_zero)

end StableHeat.Heat.Layer
