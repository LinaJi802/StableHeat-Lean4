import checks.WindowProbability
import checks.JointFinalPower
import checks.DensityByGap

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

def incrementExp (ε x : ℝ) := (1-exp (-(ε*x)))/ε

lemma integral_quotient (he : 0 < ε) (x) :
    incrementExp ε x = ∫ r in (0:ℝ)..x, exp (-(ε*r)) := by
  simp_rw [← neg_mul]
  rw [intervalIntegral.integral_comp_mul_left exp (neg_ne_zero.mpr he.ne'),integral_exp,
    mul_zero,exp_zero,smul_eq_mul,incrementExp,neg_mul]
  ring

lemma increment_order (he : 0 < ε) (hd : 0 < δ) (hle : δ ≤ ε) (hx : 0 ≤ x) :
    incrementExp ε x ≤ incrementExp δ x := by
  rw [integral_quotient he,integral_quotient hd]
  exact intervalIntegral.integral_mono_on hx (by apply Continuous.intervalIntegrable;fun_prop)
    (by apply Continuous.intervalIntegrable;fun_prop)
    (fun r hr => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hle hr.1)))

lemma increment_range (he : 0 < ε) (hx : 0 ≤ x) :
    incrementExp ε x ∈ Icc (x * exp (-(ε*x))) x := by
  have hi : IntervalIntegrable (fun r => exp (-(ε*r))) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [integral_quotient he]
  constructor
  · simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using
      intervalIntegral.integral_mono_on hx
        (intervalIntegrable_const (c:=exp (-(ε*x)))) hi
        (fun r hr => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hr.2 he.le)))
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using
    intervalIntegral.integral_mono_on hx hi (intervalIntegrable_const (c:=(1:ℝ)))
      (fun r hr => exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg he.le hr.1)))

theorem increment_limit (hx : 0 ≤ x) :
    Tendsto (fun ε => incrementExp ε x) (𝓝[>] 0) (𝓝 x) := by
  have hl : Tendsto (fun ε => x*exp (-(ε*x))) (𝓝[>] 0) (𝓝 x) := by
    simpa using! (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).mul_const x).neg.rexp.const_mul x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_mem_nhdsWithin).mono fun _ h => (increment_range h hx).1)
    ((eventually_mem_nhdsWithin).mono fun _ h => (increment_range h hx).2)

theorem increment_monotone (hx : 0 ≤ x) : Monotone (fun n => incrementExp (mesh n) x) := by
  intro n m h
  exact increment_order (mesh_pos _) (mesh_pos _)
    (one_div_le_one_div_of_le (by positivity) (by gcongr)) hx

end Details

end Manuscript

#print axioms Manuscript.Details.incrementExp
#print axioms Manuscript.Details.integral_quotient
#print axioms Manuscript.Details.increment_order
#print axioms Manuscript.Details.increment_range
#print axioms Manuscript.Details.increment_limit
#print axioms Manuscript.Details.increment_monotone

