import StableHeat.Force.Scales

/-! Choice of the late Gaussian probe. The width is fixed, independently of the number of scales. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {n M : ℝ}


def cloud (t x y : ℝ) := exp (-((y-x)/√(width*t))^2)

lemma width_pos : 0 < width := by norm_num [width]
lemma cloud_pos (t x y) : 0 < cloud t x y := exp_pos _
lemma cloud_le (t x y) : cloud t x y ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
lemma cloud_cont (t x) : Continuous (cloud t x) := by unfold cloud; fun_prop
lemma cloud_data (t x) : Data (cloud t x) :=
  ⟨BB.of_nonneg (cloud_cont _ _).measurable (fun _ => (cloud_pos _ _ _).le) (cloud_le _ _),
    fun _ => (cloud_pos _ _ _).le⟩

structure Pilot (a C n : ℝ) : Prop where
  ha : a ∈ Ioo (1:ℝ) 2
  hl : 19/10 ≤ a
  hn : 1 ≤ n
  big : 64 ≤ exp (tick n)
  linear : n ≤ exp (tick n)
  hC : 0 < C
  cap : 2*C ≤ exp (tick n)
  upper : ∀ y, StableHeat.F a y ≤ exp (tick n)*exp (-(3/8)*y^2)

lemma pilots (ha : a ∈ Ioo (1:ℝ) 2) (hl : 19/10 ≤ a) (hc : 0 < C) :
    ∀ᶠ n : ℝ in atTop, Pilot a C n := by
  obtain ⟨D,_,hd⟩ := (spectral.1 a ha).upper_bound (3/8) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop 1,tick_eventually 64,beats_linear,tick_eventually (2*C),
    tick_eventually D] with n hn hb hv he hu
  exact ⟨ha,hl,hn,hb,hv,hc,he,fun y =>
    (hd y).trans (mul_le_mul_of_nonneg_right hu (exp_pos _).le)⟩

namespace Pilot
variable (U : Pilot a C n)
include U

lemma pos : 0 < n := zero_lt_one.trans_le U.hn
lemma tickPositive : 0 < Growth.tick n := tick_pos U.pos
lemma peak : StableHeat.F a 0 ≤ exp (Growth.tick n) := by simpa using U.upper 0

lemma bound (ht : 0 < t) (x y) :
    infiniteTest a t x y ≤ t^(-p a)*exp (Growth.tick n) :=
  mul_le_mul_of_nonneg_left ((U.upper _).trans (mul_le_of_le_one_right (exp_pos _).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))) (by positivity)

lemma top (ht : 0 < t) (x y) : infiniteTest a t x y ≤ speed a n t := by
  rw [speed,mul_comm]; exact (U.bound ht x y).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith [U.tickPositive])) (by positivity))

lemma tail (ht : 0 < t) (x y) :
    infiniteTest a t x y ≤ excess a n t ∨ 1 ≤ exp (Growth.tick n)*cloud t x y := by
  by_cases h : 24*n ≤ ((y-x)/√t)^2
  · left
    rw [excess,mul_comm]
    refine mul_le_mul_of_nonneg_left ((U.upper _).trans ?_) (by positivity)
    rw [← exp_add,exp_le_exp]
    unfold Growth.tick
    linarith [U.pos]
  · right
    rw [cloud,← exp_add,one_le_exp_iff,div_pow,sq_sqrt (mul_pos width_pos ht).le]
    rw [div_pow,sq_sqrt ht.le] at h
    have he := (div_lt_iff₀ ht).mp (lt_of_not_ge h)
    rw [← sub_eq_add_neg,sub_nonneg,div_le_iff₀ (mul_pos width_pos ht)]
    unfold Growth.tick width
    linarith only [he,mul_pos U.pos ht]

end Pilot
end StableHeat.Growth
