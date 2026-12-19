import checks.BackgroundMoment
import checks.StoppingBound

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The two tests used to start the estimates in Step 3 of Lemma 4.1. -/

def initialRoof (a C D : ℝ) := (1/2:ℝ)^(-p a) * (1+C*D) * exp 1

lemma initial_guard (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D) (hc : 0 ≤ C)
    (ht : T ∈ Icc (1/2:ℝ) (5/4)) (hx : x ∈ Icc (-1:ℝ) 1) (y) :
    zoom a T x (guardTest a C) y ≤ initialRoof a C D * window (1/32) 1 0 y := by
  have ht' : 0 < T := lt_of_lt_of_le (by norm_num) ht.1
  have hx' : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
  have h₂ : y^2 ≤ 5/2*((y-x)^2/T)+2 := by
    have he := div_le_div_of_nonneg_left (sq_nonneg (y-x)) ht' ht.2
    nlinarith only [hx',sq_nonneg (y-2*x),he]
  have h₃ : bell (coord T x y) ≤ exp 1*window (1/32) 1 0 y := by
    rw [bell,coord,window,sub_zero,sqrt_one,div_one,← exp_add,exp_le_exp,div_pow,sq_sqrt ht'.le]
    linarith only [h₂,div_nonneg (sq_nonneg (y-x)) ht'.le]
  have hD := hd.1
  have h₄ := (guard_upper hd hc _).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hp := neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le)
  have hu := rpow_le_rpow_of_nonpos (by norm_num) ht.1 hp
  exact (mul_le_mul hu h₄ ((guard_data ha hc).nn _) (by positivity)).trans_eq (by
    unfold initialRoof; ring)

theorem initial_y (ha : a ∈ Ioo (1:ℝ) 2) (hd : Roof a D) (hc : 0 ≤ C)
    (hy : eval η (window (1/32) 1 0) ≤ R)
    (ht : T ∈ Icc (1/2:ℝ) (5/4)) (hx : x ∈ Icc (-1:ℝ) 1) :
    eval η (zoom a T x (guardTest a C)) ≤ initialRoof a C D * R := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht.1
  have hφ := zoom_data (guard_data ha hc) hT a x
  have hw := window_data (by norm_num : (0:ℝ) ≤ 1/32) 1 0
  refine le_trans (b := eval η (fun y => initialRoof a C D * window (1/32) 1 0 y))
    (integral_mono hφ.integrable (hw.integrable.const_mul _) (initial_guard ha hd hc ht hx)) ?_
  rw [eval_scale]
  have hD := hd.1
  exact mul_le_mul_of_nonneg_left hy (by unfold initialRoof; positivity)

def firstCap (a C : ℝ) := (1/2:ℝ)^(-p a) * C

lemma carrier_ceiling (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 ≤ C)
    (ht : 1/2 ≤ T) (x t y : ℝ) :
    zoom a (T - T*(1-exp (-t))) x (carrier a (spatial a C)) y ≤
      firstCap a C * exp (p a*t) := by
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) ht
  have hp := neg_nonpos.mpr (zero_le_one.trans (one_lt_p ha).le)
  have hu := rpow_le_rpow_of_nonpos (by norm_num) ht hp
  have he (y) : bell y ≤ 1 := exp_le_one_iff.mpr (by linarith only [sq_nonneg y])
  rw [zoom,carrier_spatial ha,show T-T*(1-exp (-t)) = T*exp (-t) by ring,
    mul_rpow hT.le (exp_pos _).le,← exp_mul,neg_mul_neg,mul_comm t]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hu (exp_pos _).le)
    (mul_le_of_le_one_right hc (he _)) (mul_nonneg hc (bell_data.nn _)) (by positivity)).trans_eq ?_
  unfold firstCap
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.initial_guard
#print axioms StableHeat.Growth.Sampling.initial_y
#print axioms StableHeat.Growth.Sampling.carrier_ceiling

