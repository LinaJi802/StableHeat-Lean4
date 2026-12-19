import checks.WindowIncrement

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Both ways that a path can fail to contribute: failure of the
initial screen and stopping before the right endpoint. -/
open Classical
variable {Y L' j H : ℝ → ℝ} {u : ℝ}
variable {E : ℝ}

namespace Eligible
variable (Q : Eligible a C b l L D R T u Y L' j H g E)
include Q

lemma terminal (he : gate L T R Y L' u) :
    reward a C b u (u-L) j H (max (u-L) (min u T)) ≤
      yieldAt a b L R T u Y L' j E + earlyFlag l T := by
  have ht : u-L ≤ min u T := le_min (sub_le_self _ Q.period) he.1.le
  rw [max_eq_right ht]
  by_cases h : u < T
  · rw [min_eq_left h.le,reward_end,yieldAt,ite_eq_left (And.intro he h),Q.last h]
    exact le_add_of_nonneg_right (flag_range _ _).1
  have hx := (Q.data he).stopped_reward Q.alpha Q.positive Q.b_gt Q.time.1.le ⟨ht,le_rfl⟩
  have hf : earlyFlag l T = 1 := ite_eq_left ((le_of_not_gt h).trans_lt Q.time.2)
  rw [hf]
  exact hx.2.trans (le_add_of_nonneg_left Q.paid.1)

theorem final_step
    (hi : gate L T R Y L' u →
      IntegrableOn (productDrift a C b u (u-L) j H g) (Ioc (u-L) (min u T))) :
    entryValue a C b L D R + testIncrement a C b L R T u Y L' j H g T ≤
      yieldAt a b L R T u Y L' j E + waste a C b l L D R T Y L' j u := by
  by_cases he : gate L T R Y L' u
  · have hw := waste_bound Q.alpha Q.positive Q.b_gt Q.period Q.periodCost Q.cutoff l T u Y L' j
    linarith only [Q.local_step he le_rfl (hi he),Q.terminal he,hw]
  rw [testIncrement,ite_eq_right he,add_zero]
  have hp := entry_range Q.alpha Q.positive Q.b_gt Q.period Q.periodCost Q.cutoff
  have hx := missed Q.time Q.period Q.cutoff he
  have hv := mul_le_mul_of_nonneg_left hx hp.1.le
  have hy := mul_le_of_le_one_left (flag_range l T).1 hp.2
  have hl := loss_nn Q.alpha Q.positive Q.b_gt Q.nn L u
  unfold waste
  linarith only [hv,hy,hl,Q.paid.1,(flag_range l T).1]

end Eligible

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Eligible.terminal
#print axioms StableHeat.Growth.Sampling.Eligible.final_step

