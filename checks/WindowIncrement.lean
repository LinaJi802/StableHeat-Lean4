import checks.WindowReward

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The upper bound on the centered noise holds at every cutoff.
The stronger inequality with the terminal payoff is needed only once
the cutoff agrees with ω. -/
open Classical
variable {Y L' j H : ℝ → ℝ} {u : ℝ}
variable {E : ℝ}

structure Eligible (a C b l L D R T u : ℝ) (Y L' j H g : ℝ → ℝ) (E : ℝ) : Prop where
  alpha : a ∈ Ioo (1:ℝ) 2
  positive : 0 < C
  b_gt : 1 < b
  period : 0 ≤ L
  periodCost : 0 ≤ D
  cutoff : 0 < R
  time : u ∈ Ioo (l/2+L) (l-1)
  nn : ∀ᵐ t ∂volume.restrict (Ioc (l/2) T), 0 ≤ j t
  data : gate L T R Y L' u → RelativeBounds a C b l L T u j H g
  start : gate L T R Y L' u → exp (-(D*R)) ≤ H (u-L)
  last : u < T → E = H u

namespace Eligible
variable (Q : Eligible a C b l L D R T u Y L' j H g E)
include Q

lemma nonnegative : 0 ≤ waste a C b l L D R T Y L' j u :=
  (add_nonneg (flag_range l T).1 (loss_nn Q.alpha Q.positive Q.b_gt Q.nn L u)).trans
    (waste_bound Q.alpha Q.positive Q.b_gt Q.period Q.periodCost Q.cutoff _ _ _ _ _ _)

lemma paid : yieldAt a b L R T u Y L' j E ∈ Icc 0 1 :=
  yield_range Q.alpha Q.positive Q.b_gt Q.period Q.time.1.le Q.data Q.last

lemma local_step (h : gate L T R Y L' u) (ht : t ≤ T)
    (hi : IntegrableOn (productDrift a C b u (u-L) j H g) (Ioc (u-L) (min u t))) :
    entryValue a C b L D R + testIncrement a C b L R T u Y L' j H g t ≤
      reward a C b u (u-L) j H (max (u-L) (min u t)) + loss a C b l L T j u := by
  rw [entryValue,testIncrement,ite_eq_left h]
  exact (add_le_add (mul_le_mul_of_nonneg_left (Q.start h) (exp_pos _).le) le_rfl).trans
    ((Q.data h).stopped_loss Q.alpha Q.positive Q.b_gt Q.time.1.le (min_le_min le_rfl ht) hi)

lemma bounded (ht : t ≤ T)
    (hi : gate L T R Y L' u →
      IntegrableOn (productDrift a C b u (u-L) j H g) (Ioc (u-L) (min u t))) :
    testIncrement a C b L R T u Y L' j H g t ≤ 1 + waste a C b l L D R T Y L' j u := by
  by_cases he : gate L T R Y L' u
  · have hp := Q.period
    have hv : max (u-L) (min u t) ∈ Icc (u-L) (min u T) :=
      ⟨le_max_left _ _,max_le (le_min (by linarith) he.1.le) (min_le_min le_rfl ht)⟩
    have hh := (Q.data he).stopped_reward Q.alpha Q.positive Q.b_gt Q.time.1.le hv
    have hw := waste_bound Q.alpha Q.positive Q.b_gt hp Q.periodCost Q.cutoff l T u Y L' j
    have hx := (entry_range Q.alpha Q.positive Q.b_gt hp Q.periodCost Q.cutoff).1
    linarith only [Q.local_step he ht (hi he),hh.2,hw,hx,(flag_range l T).1]
  rw [testIncrement,ite_eq_right he]
  exact add_nonneg zero_le_one Q.nonnegative

end Eligible

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Eligible.paid
#print axioms StableHeat.Growth.Sampling.Eligible.local_step
#print axioms StableHeat.Growth.Sampling.Eligible.bounded

