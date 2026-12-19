import StableHeat.Roll.Total

/-! A positive lower bound for the price when the weighted difference dominates the old coefficient. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def floorRate (a : ℝ) := price a (7/8) 1 1 1

lemma loss_strict (hw : 0 < w) : 0 < loss (7/8) w := by
  have he : 0 < elastic (7/8) (w/2) :=
    mul_pos (by norm_num) (sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)))
  have hh : 0 ≤ w/2 := by positivity
  linarith only [loss_tangent mode7 hh hw.le,loss_nn mode7 hh,
    mul_pos he (by linarith : 0 < w-w/2)]

lemma floor_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < floorRate a := by
  have hp := zero_lt_one.trans ha.1
  have hx : (nu a) ≠ 0 := by
    intro hh
    have ht := Levy.tail ha zero_lt_one
    rw [hh,Measure.restrict_zero,integral_zero_measure] at ht
    exact (show 0 < cAlpha a*1^(-a)/a from div_pos (mul_pos (Levy.c_pos ha)
      (rpow_pos_of_pos zero_lt_one _)) hp).ne ht
  let : NeZero (nu a) := ⟨hx⟩
  have hn := price_nn a mode7 zero_le_one 1 zero_le_one
  apply hn.lt_of_ne
  intro h
  have he := (integral_eq_zero_iff_of_nonneg_ae ((Levy.ae_pos a).mono fun _ hz =>
    charge_nn mode7 zero_le_one zero_le_one 1 hz.le)
    (charge_int ha mode7 zero_le_one zero_le_one zero_le_one)).mp h.symm
  obtain ⟨z,hz,hh⟩ := ((Levy.ae_pos a).and he).exists
  have hw : 0 < weight 1 1 z := by
    rw [weight,one_mul,one_mul]; exact sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact (mul_pos (exp_pos (-(1*z))) (loss_strict hw)).ne' hh

lemma weight_lower (hk : 1 ≤ k) (x z : ℝ) : weight 1 (k*x) z ≤ weight k x z := by
  have hp := zero_lt_one.trans_le hk
  have hi := weight_scale zero_le_one (h := 1/k)
    ⟨by positivity,(div_le_one hp).mpr hk⟩ (k*x) z
  have he := mul_le_mul_of_nonneg_left hi hp.le
  rw [← mul_assoc,mul_one_div_cancel hp.ne',one_mul,weight,weight,
    show k*x*(1/k*z) = x*z by field_simp,one_mul] at he
  simpa only [weight,one_mul] using he

lemma price_lower (ha : a ∈ Ioo (1:ℝ) 2) (hk : 1 ≤ k) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hi : v ≤ k*x) : floorRate a * (k*x)^a ≤ price a (7/8) k v x := by
  have hp := zero_le_one.trans hk
  rcases (mul_nonneg hp hx).eq_or_lt with he|he
  · rw [← he,zero_rpow (zero_lt_one.trans ha.1).ne',mul_zero]
    exact price_nn a mode7 hp _ hx
  obtain ⟨hj,hh⟩ := price_scale ha mode7 zero_le_one zero_le_one zero_le_one he
  rw [floorRate,mul_comm,← hh]
  refine integral_mono_ae hj (charge_int ha mode7 hp hv hx) ?_
  filter_upwards [Levy.ae_pos a] with z hz
  have h₁ := loss_mono mode7 (weight_bd zero_le_one he.le hz.le).1 (weight_lower hk x z)
  rw [charge,charge,one_mul,show weight 1 1 (k*x*z) = weight 1 (k*x) z by simp [weight]]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hi hz.le))) h₁
    (loss_nn mode7 (weight_bd zero_le_one he.le hz.le).1) (exp_pos _).le

end StableHeat.Growth
