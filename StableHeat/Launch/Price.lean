import StableHeat.Launch.Initial
import StableHeat.Dues.Payment

/-! Cost of the background at the initial time and a lower bound for the regularized gap. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


variable {S ξ : ℝ} {Q : Mix.Model a} {R' : ℝ}

def Roof (a D : ℝ) := 0 < D ∧ ∀ y, StableHeat.F a y ≤ D*exp (-(1/3)*y^2)
lemma roof (ha : a ∈ Ioo (1:ℝ) 2) : ∃ D, Roof a D :=
  (spectral.1 a ha).upper_bound (1/3) (by norm_num) (by norm_num)

lemma Focus.roof (U : Focus S h ξ T x) (W : Pilot a C n) (hh : 0 < h)
    (hd : Roof a D) (hq : Reach Q R' n) (ht : t < T)
    (hs : (T-t)*exp (tick n) ≤ T-S) (y) :
    backTest a n T x t S y ≤ (2^p a*(D+1)*exp 1*h^(-p a))*window (1/32) h ξ y := by
  let v := exp (-(1/3)*((y-x)/√(T-S))^2)
  have hp := rpow_pos_of_pos (U.time_pos hh) (-p a)
  have hv : 0 < v := exp_pos _
  have he : cone a T x S y ≤ (T-S)^(-p a)*(D*v) :=
    mul_le_mul_of_nonneg_left (hd.2 _) hp.le
  have hi := W.return_est hq ht hs x y
  have hj : decay a n*(T-S)^(-p a)*v ≤ (T-S)^(-p a)*v :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hp.le (decay_le W.ha W.pos)) hv.le
  refine le_trans (b := (T-S)^(-p a)*(D+1)*v) (by unfold v at *; linarith only [hi,he,hj]) ?_
  have hu := mul_le_mul
    (mul_le_mul_of_nonneg_right (U.power W.ha hh).2 (add_nonneg hd.1.le zero_le_one))
    (U.upper_window hh y) hv.le (mul_nonneg (by positivity) (add_nonneg hd.1.le zero_le_one))
  linarith only [hu]

lemma Prepared.back (J : Prepared a R z h ξ μ η) (U : Focus S h ξ T x) (W : Pilot a C n) (hh : 0 < h)
    (hd : Roof a D) (hq : Reach Q R' n) (ht : t < T)
    (hs : (T-t)*exp (tick n) ≤ T-S) :
    eval η (backTest a n T x t S) ≤ background a R D := by
  have hv := (terminal_data W.ha n (sub_pos.mpr ht) x).sol W.ha (t-S)
  have hw := window_data (by norm_num : (0:ℝ) ≤ 1/32) h ξ
  have hd' := hd.1
  let b := 2^p a*(D+1)*exp 1*h^(-p a)
  have hb : 0 ≤ b := by unfold b; positivity
  refine le_trans (b := eval η (fun y => b * window (1/32) h ξ y))
    (integral_mono hv.integrable (hw.integrable.const_mul _) (U.roof W hh hd hq ht hs)) ?_
  rw [eval_scale]
  apply (mul_le_mul_of_nonneg_left J.low hb).trans
  unfold b background
  linarith only [congrArg (fun w => 2^p a*(D+1)*exp 1*R*w) (negative_cancel hh (p a))]

lemma gap_lower (hd : 0 < δ) (hx : 0 ≤ x) (hu : x ≤ C) : x/(1+C) ≤ gap δ x := by
  have hc := hx.trans hu
  have hh : (1+x)*exp (-x) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp x]
  refine (div_le_div_of_nonneg_left hx (by positivity) (add_le_add le_rfl hu)).trans ?_
  rw [div_le_iff₀ (by positivity),gap]
  nlinarith only [hh,hd,hx,mul_nonneg hd.le hx]

end StableHeat.Growth
