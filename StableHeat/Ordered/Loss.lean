import StableHeat.Ordered.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Concavity loss, its tangent and two powers used for the change of law. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def gain (b w : ℝ) := (1+w)^b-1
def loss (b w : ℝ) := b*w-gain b w
def elastic (b w : ℝ) := b * (1-(1+w)^(b-1))

lemma concave (hb : Mode b) (hw : 0 < 1+w) : gain b w ≤ b*w := by
  have hp := hb.pos
  have h₁ := rpow_pos_of_pos hw b
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ (1+w)^b-1 by linarith)
    ((one_le_inv₀ hp).mpr hb.le)
  rw [add_sub_cancel,← rpow_mul hw.le,mul_inv_cancel₀ hp.ne',rpow_one] at h
  unfold gain
  have he := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ hp.ne'] at he
  linarith

lemma tangent (hb : Mode b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1+y)^b ≤ (1+x)^b + b*(1+x)^(b-1)*(y-x) := by
  have hx' : 0 < 1+x := by positivity
  have hp := concave hb (w := (1+y)/(1+x)-1) (by rw [add_sub_cancel]; positivity)
  rw [gain,add_sub_cancel,div_rpow (by positivity) hx'.le] at hp
  rw [rpow_sub hx',rpow_one]
  have h := mul_le_mul_of_nonneg_left hp (rpow_pos_of_pos hx' b).le
  rw [mul_sub,mul_div_cancel₀ _ (rpow_pos_of_pos hx' b).ne'] at h
  field_simp at h ⊢
  linarith

lemma loss_tangent (hb : Mode b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loss b x-loss b y ≤ elastic b x*(x-y) := by
  unfold loss gain elastic
  linarith [tangent hb hx hy]

lemma elastic_nn (hb : Mode b) (hw : 0 ≤ w) : 0 ≤ elastic b w :=
  mul_nonneg hb.pos.le (sub_nonneg.mpr
    (rpow_le_one_of_one_le_of_nonpos (by linarith) (sub_nonpos.mpr hb.le)))

lemma loss_mono (hb : Mode b) (hx : 0 ≤ x) (hy : x ≤ y) : loss b x ≤ loss b y :=
  sub_nonpos.mp ((loss_tangent hb hx (hx.trans hy)).trans
    (mul_nonpos_of_nonneg_of_nonpos (elastic_nn hb hx) (sub_nonpos.mpr hy)))

lemma gain_nn (hb : Mode b) (hw : 0 ≤ w) : 0 ≤ gain b w :=
  sub_nonneg.mpr (one_le_rpow (by linarith) hb.pos.le)
lemma loss_nn (hb : Mode b) (hw : 0 ≤ w) : 0 ≤ loss b w :=
  sub_nonneg.mpr (concave hb (by positivity))

lemma loss_cost (hb : Mode b) (hw : 0 ≤ w) : loss b w ≤ Jet.cost w := by
  have hu := hb.le
  have hp := hb.pos
  have hs : (1+w)^(-1:ℝ) ≤ (1+w)^(b-1) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  rw [rpow_neg (by positivity),rpow_one] at hs
  have hv : 1 - (1+w)^(b-1) ≤ w := by
    have hk : 1-w ≤ (1+w)⁻¹ := by
      rw [← one_div,le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have he : elastic b w ≤ Jet.cap w :=
    le_min ((mul_le_of_le_one_right hp.le
      (sub_le_self _ (rpow_nonneg (by positivity) _))).trans hu)
      ((mul_le_mul_of_nonneg_left hv hp.le).trans (mul_le_of_le_one_left hw hu))
  have ht := loss_tangent hb hw le_rfl
  rw [show loss b 0 = 0 by simp [loss,gain],sub_zero,sub_zero] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right he hw)

lemma loss_compare (hw : 0 ≤ w) :
    2 * elastic (7/8) w * w - 7/4 * loss (7/8) w ≤ loss (1/2) w := by
  let t := (1+w)^(1/8:ℝ)
  have ht : 1 ≤ t := one_le_rpow (by linarith) (by norm_num)
  have hp : 0 < t := zero_lt_one.trans_le ht
  have he (n : ℕ) : t^n = (1+w)^((1/8:ℝ)*n) :=
    (rpow_mul_natCast (by positivity : 0 ≤ 1+w) _ _).symm
  have h₁ := he 8
  have h₂ := he 7
  have h₃ := he 4
  norm_num at h₁ h₂ h₃
  unfold elastic loss gain
  rw [show (7/8:ℝ)-1 = -(1/8) by norm_num,rpow_neg (by positivity : 0 ≤ 1+w),← h₂,← h₃]
  change 2*(7/8*(1-t⁻¹))*w-7/4*(7/8*w-(t^7-1)) ≤ 1/2*w-(t^4-1)
  rw [show w = t^8-1 by linarith only [h₁]]
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ hp
  let u := t-1
  have hu : 0 ≤ u := sub_nonneg.mpr ht
  field_simp
  ring_nf
  generalize ht' : t = q at *
  rw [show q = 1 + (q-1) by ring]
  generalize he' : q-1 = z
  have hz : 0 ≤ z := by linarith
  ring_nf; positivity

end StableHeat.Growth
