import checks.GapMark
import checks.Transport

/-! Spatial rates in (4.6), written as densities for ordered time slices. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

def bg (a : ℝ) (V g : ℝ → ℝ) (y : ℝ) := base a (g y) (V y)
def dx (a : ℝ) (V f g : ℝ → ℝ) (y : ℝ) := offset a (f y) (g y) (V y)
def star (a D : ℝ) (V f g : ℝ → ℝ) (y : ℝ) := (dx a V f g y / D)^a
def rate (a D : ℝ) (V f g : ℝ → ℝ) (y : ℝ) := costRate a D (bg a V g y) (dx a V f g y)
def excess (V f g : ℝ → ℝ) (y : ℝ) := (f y - g y) * V y
def psi (a D : ℝ) (V f g : ℝ → ℝ) (y : ℝ) := excess (source a V) f g y / D

lemma dx_bound (ha : 1 < a) (hy : 0 ≤ y) (hx : y ≤ x) (hv : 0 ≤ v) :
    (offset a x y v)^a ≤ (x-y) * v^a := by
  have hp := zero_lt_one.trans ha
  rw [offset,mul_rpow hv (sub_nonneg.mpr (root_order hp hy hx)),mul_comm]
  exact mul_le_mul_of_nonneg_right (Cut.coeff ha hy hx).1 (rpow_nonneg hv _)

lemma mixed (ha : 1 < a) (hy : 0 ≤ y) (hx : y ≤ x) (hv : 0 ≤ v) (hD : 0 < D) :
    a*(base a y v)^(a-1)*(offset a x y v / D) ≤ (x-y)*v^a/D := by
  rw [base,mul_rpow hv (root_nonneg _ hy),mul_div_assoc',div_le_div_iff_of_pos_right hD,
    rpow_split ha hv,offset]
  have he := mul_le_mul_of_nonneg_right (root_tangent ha hy hx)
    (mul_nonneg (rpow_nonneg hv (a-1)) hv)
  linarith only [he]

lemma point (ha : a ∈ Ioo (1:ℝ) 2) (hy : 0 ≤ y) (hx : y ≤ x) (hv : 0 ≤ v)
    (hD : 0 < D) (hu : D ≤ 1) :
    (offset a x y v / D)^a ≤ comparison a * costRate a D (base a y v) (offset a x y v) +
      (x-y)*v^a/D := by
  have hb : 0 ≤ base a y v := mul_nonneg hv (root_nonneg a hy)
  have ho := offset_nn (zero_lt_one.trans ha.1) hy hx hv
  have hl := div_nonneg ho hD.le
  rcases le_total (2*base a y v) (offset a x y v / D) with he|he
  · exact (reverse_one ha hD hu hb ho he).trans (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hx) (rpow_nonneg hv _)) hD.le))
  refine le_add_of_nonneg_of_le (mul_nonneg (pos ha).le (rate_bound ha hD hb ho).1) ?_
  rw [rpow_split ha.1 hl]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hl) (mixed ha.1 hy hx hv hD)
  refine (rpow_le_rpow hl he (sub_nonneg.mpr ha.1.le)).trans ?_
  rw [mul_rpow zero_le_two hb]
  exact mul_le_mul_of_nonneg_right (tangentFactor ha) (rpow_nonneg hb _)

lemma rate_meas (a D : ℝ) (hv : Measurable V) (hf : Measurable f) (hg : Measurable g) :
    Measurable (rate a D V f g) := by
  have hm : Measurable (fun q : ℝ × ℝ =>
      density D (bg a V g q.1) (dx a V f g q.1) q.2) := by
    unfold density quadratic boost dx bg base offset root
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right' (ν := nu a) |>.measurable

lemma excess_int (S : Scene f g) (hv : Data V) :
    Integrable (excess V f g) ∧ (∫ y, excess V f g y) = spread V f g := by
  have hi := S.high.integral hv.toBB
  have hj := S.low.integral hv.toBB
  have he : excess V f g = (fun y => f y * V y) - (fun y => g y * V y) := by
    funext y; exact sub_mul (f y) (g y) (V y)
  rw [he,spread,pair,pair]
  exact ⟨hi.sub hj,integral_sub' hi hj⟩

lemma star_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hD : 0 < D) :
    Integrable (star a D V f g) := by
  have hf := S.high.meas
  have hg := S.low.meas
  have hw := hv.meas
  have hm : Measurable (star a D V f g) := by unfold star dx offset root; fun_prop
  have hp := zero_lt_one.trans ha.1
  refine ((excess_int S (power_data hv hp.le)).1.div_const (D^a)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [S.order] with y hy
  have hn : 0 ≤ dx a V f g y := offset_nn hp (S.low.nn y) hy (hv.nn y)
  rw [star,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (div_nonneg hn hD.le) _),
    div_rpow hn hD.le]
  exact div_le_div_of_nonneg_right (dx_bound ha.1 (S.low.nn y) hy (hv.nn y))
    (rpow_nonneg hD.le _)

lemma upper_ae (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hD : 0 < D) :
    ∀ᵐ y ∂volume, rate a D V f g y ∈ Icc 0 (16 * star a D V f g y) := by
  filter_upwards [S.order] with y hy
  exact rate_bound ha hD (mul_nonneg (hv.nn y) (root_nonneg a (S.low.nn y)))
    (offset_nn (zero_lt_one.trans ha.1) (S.low.nn y) hy (hv.nn y))

lemma rate_int (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V) (hD : 0 < D) :
    Integrable (rate a D V f g) := by
  refine ((star_int S ha hv hD).const_mul 16).mono'
    (rate_meas a D hv.meas S.high.meas S.low.meas).aestronglyMeasurable ?_
  filter_upwards [upper_ae S ha hv hD] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg hy.1]; exact hy.2

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.point
#print axioms StableHeat.Growth.Sampling.rate_int

