import StableHeat.Jump.Mark
import StableHeat.Both.Measurable

/-! Heat kernel powers, the two jump amplitudes, and the zero-mass case. -/
noncomputable section
namespace StableHeat.Jump
open Set Real Filter Topology MeasureTheory SPDE SPDE.Dynkin Heat Bands
variable {a h x : ℝ} {f g : ℝ → ℝ}

def heatPow (a h : ℝ) := h^((1-a)/2)
def weight (a h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) := heatTest h x y ^ a * (f y+g y)
def plus (a h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  heatTest h x y * (root a (f y)+root a (g y))
def minus (a h x : ℝ) (f g : ℝ → ℝ) (y : ℝ) :=
  heatTest h x y * (root a (f y)-root a (g y))

lemma heatPow_pos (a) (hh : 0 < h) : 0 < heatPow a h := rpow_pos_of_pos hh _
lemma heat_pos (hh : 0 < h) (x y) : 0 < heatTest h x y := K_pos hh _
lemma power_bound (ha : 1 < a) (hh : 0 < h) (x y) :
    heatTest h x y ^ a ≤ Both.cap a*heatPow a h*heatTest h x y := by
  have hp := heat_pos hh x y
  have he := rpow_le_rpow hp.le (K_bound hh (y-x)) (sub_nonneg.mpr ha.le)
  have hk : (Form.Z/√h)^(a-1) = Both.cap a*heatPow a h := by
    rw [div_rpow Form.Z_pos.le (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul hh.le,
      Both.cap,heatPow,show (1-a)/2 = -(1/2*(a-1)) by ring,rpow_neg hh.le,div_eq_mul_inv]
  rw [hk] at he
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right he hp.le)
  rw [← rpow_add_one hp.ne',sub_add_cancel]

lemma plus_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    0 ≤ plus a h x f g y := mul_nonneg (heat_pos hh _ _).le
      (add_nonneg (root_nonneg _ (hf.nn _)) (root_nonneg _ (hg.nn _)))
lemma abs_minus (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    |minus a h x f g y| ≤ plus a h x f g y := by
  rw [minus,abs_mul,abs_of_pos (heat_pos hh _ _)]
  apply mul_le_mul_of_nonneg_left _ (heat_pos hh x y).le
  rw [abs_le]
  constructor <;> linarith only [root_nonneg a (hf.nn y),root_nonneg a (hg.nn y)]

lemma same_sign {d t u v : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (he : 0 < d*(u-v)) : 0 ≤ d*(t*(root a u-root a v)) := by
  rw [mul_left_comm]
  apply mul_nonneg ht
  rcases mul_pos_iff.mp he with h|h
  · exact mul_nonneg h.1.le (sub_nonneg.mpr (root_mono ha hv (sub_pos.mp h.2).le))
  · exact mul_nonneg_of_nonpos_of_nonpos h.1.le
      (sub_nonpos.mpr (root_mono ha hu (sub_neg.mp h.2).le))

lemma weight_nn (a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    0 ≤ weight a h x f g y := mul_nonneg (rpow_nonneg (heat_pos hh _ _).le _)
      (add_nonneg (hf.nn _) (hg.nn _))

lemma plus_power (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x y) :
    plus a h x f g y ^ a ≤ 4 * weight a h x f g y := by
  rw [plus,mul_rpow (heat_pos hh _ _).le
    (add_nonneg (root_nonneg _ (hf.nn _)) (root_nonneg _ (hg.nn _))),weight,mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left ((plus_le ha.1 (hf.nn _) (hg.nn _)).trans
    (mul_le_mul_of_nonneg_right (doubled ha) (add_nonneg (hf.nn _) (hg.nn _))))
      (rpow_nonneg (heat_pos hh _ _).le _)

lemma weight_budget (ha : 1 < a) (hh : 0 < h) (hf : Slice f) (hg : Slice g) (x) :
    Budget volume (weight a h x f g) (Both.cap a*heatPow a h*A h x f g) := by
  have hb := (heatTest_data hh x).toBB
  have hi := hf.integral hb
  have hj := hg.integral hb
  have hu : Budget volume (fun y => f y*heatTest h x y+g y*heatTest h x y) (A h x f g) :=
    ⟨ae_of_all _ fun _ => add_nonneg (mul_nonneg (hf.nn _) (heat_pos hh _ _).le)
      (mul_nonneg (hg.nn _) (heat_pos hh _ _).le),hi.add hj,(integral_add hi hj).le⟩
  refine (hu.scale (mul_nonneg (Both.cap_pos a).le (heatPow_pos a hh).le)).mono
    (hb.meas.pow_const _ |>.mul (hf.meas.add hg.meas))
    (ae_of_all _ (weight_nn _ hh hf hg _)) (ae_of_all _ fun y => ?_)
  change heatTest h x y ^ a * (f y+g y) ≤ _ * (f y*heatTest h x y+g y*heatTest h x y)
  rw [← add_mul,mul_comm (f y+g y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_bound ha hh x y) (add_nonneg (hf.nn _) (hg.nn _))

lemma av_zero (hh : 0 < h) (hf : Slice f) (he : av h x f = 0) : f =ᵐ[volume] 0 := by
  have hi := hf.integral (heatTest_data hh x).toBB
  have hz := (integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (hf.nn y) (heat_pos hh x y).le) hi).mp he
  filter_upwards [hz] with y hy
  exact (mul_eq_zero.mp hy).resolve_right (heat_pos hh _ _).ne'

lemma A_zero (hh : 0 < h) (hf : Slice f) (hg : Slice g) (he : A h x f g = 0) :
    ∀ᵐ y, f y = 0 ∧ g y = 0 := by
  have hu := av_nn hh hf.nn x
  have hv := av_nn hh hg.nn x
  unfold A at he
  exact (av_zero hh hf (x := x) (by linarith)).and (av_zero hh hg (x := x) (by linarith))

end StableHeat.Jump
