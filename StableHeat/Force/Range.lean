import StableHeat.Force.Pilot

/-! Uniform bounds in the small-mass region before and during the last sampling period. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


def target (a C z h : ℝ) := C*z*h^p a

structure Regime (a C n z h : ℝ)  : Prop extends Pilot a C n where
  hz : 0 < z
  hh : 0 < h
  small : z ≤ exp (-4*n)

namespace Regime
variable (U : Regime a C n z h)
include U

lemma goal_pos : 0 < target a C z h := mul_pos (mul_pos U.hC U.hz) (rpow_pos_of_pos U.hh _)
lemma last_pos : 0 < late h n := late_pos U.hh n

lemma absorb (he : tick n + x ≤ y) : 64*exp x ≤ exp y :=
  (mul_le_mul_of_nonneg_right U.big (exp_pos _).le).trans
    ((exp_add _ _).symm.trans_le (exp_le_exp.mpr he))

lemma range (ht : late h n ≤ t) (hm : M ≤ 2*target a C z h) :
    t^(-p a)*M ≤ exp (29/25*n)*z := by
  have hh := U.last_pos.trans_le ht
  apply (mul_le_mul_of_nonneg_left hm (rpow_nonneg hh.le _)).trans
  rw [target,show t^(-p a)*(2*(C*z*h^p a)) = (2*C)*(t^(-p a)*h^p a)*z by ring]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul U.cap
    (ratio_scale U.ha U.hl U.pos.le U.hh ht) (by have := U.hh; positivity) (exp_pos _).le).trans ?_) U.hz.le
  rw [← exp_add,exp_le_exp]
  unfold tick; linarith [U.pos]

lemma mass (ht : late h n ≤ t) (hm : M ≤ 2*target a C z h) :
    speed a n t * M ≤ exp (233/200*n)*z := by
  rw [speed,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (U.range ht hm) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ U.hz.le
  rw [exp_le_exp]; unfold tick; linarith [U.pos]

lemma tiny (ht : late h n ≤ t) (hm : M ≤ 2*target a C z h) :
    speed a n t * M ≤ 1/64 := by
  apply (U.mass ht hm).trans
  apply (mul_le_mul_of_nonneg_left U.small (exp_pos _).le).trans
  rw [← exp_add,le_div_iff₀ (by norm_num),mul_comm,← exp_zero]
  apply U.absorb
  unfold tick; linarith [U.pos]

lemma tail_mass (ht : late h n ≤ t) (hm : M ≤ 2*target a C z h) :
    64*(excess a n t * M) ≤ exp (-n)*cutoff z n := by
  rw [excess,mul_assoc,cutoff]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (U.range ht hm) (exp_pos _).le)
    (by norm_num : (0:ℝ) ≤ 64)).trans
  rw [← mul_assoc (exp _),← exp_add,← mul_assoc 64,mul_comm z,← mul_assoc (exp (-n)),← exp_add]
  apply mul_le_mul_of_nonneg_right (U.absorb _) U.hz.le
  unfold tick; linarith [U.pos]

lemma first_small : 2*first z n ≤ exp (-n)*cutoff z n := by
  rw [first,mul_left_comm]
  unfold cutoff
  rw [mul_left_comm (exp (-n)),← exp_add]
  apply mul_le_mul_of_nonneg_left _ U.hz.le
  refine (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 64) (exp_pos _).le).trans (U.absorb ?_)
  unfold tick; linarith [U.pos]

lemma threshold (hx : x ≤ exp (233/200*n)*z) :
    gap (first z n) x ≤ exp (59/50*n)*cutoff z n := by
  have hd := U.hz
  have hh : first z n ≤ exp (233/200*n)*z := by
    rw [first,mul_comm]; apply mul_le_mul_of_nonneg_right _ hd.le
    rw [exp_le_exp]; linarith [U.pos]
  refine le_trans (b := 64*(exp (233/200*n)*z)) ?_ ?_
  · unfold gap
    linarith [add_one_le_exp (-x),mul_pos (exp_pos (233/200*n)) hd]
  rw [cutoff,mul_comm z,← mul_assoc (exp _),← exp_add,← mul_assoc]
  apply mul_le_mul_of_nonneg_right (U.absorb _) hd.le
  unfold tick; linarith [U.pos]

lemma near (ht : 0 < t) (hx : x ≤ narrow a n t) :
    speed a n t * exp (tick n) * x ≤ 1/64 := by
  apply (mul_le_mul_of_nonneg_left hx (mul_nonneg (speed_pos _ _ ht).le (exp_pos _).le)).trans
  rw [speed,narrow,show ∀ u v w : ℝ, u*t^(-p a)*v*(w*t^p a) =
    u*v*w*(t^(-p a)*t^p a) from fun u v w => by ring,negative_cancel ht,mul_one,← exp_add,
    ← exp_add,le_div_iff₀ (by norm_num),mul_comm,← exp_zero]
  exact U.absorb (by linarith [U.tickPositive])

end Regime
end StableHeat.Growth
