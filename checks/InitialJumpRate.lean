import checks.ShiftedLaplaceBound
import checks.EffectiveIntegrals
import StableHeat.Picard.Activity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

def initialRate (a d : ℝ) (μ : SPDE.State) (s : ℝ) :=
  cAlpha a / a * d^(-a) * exp (-kill a d * s) * mass μ

theorem initial_jump_rate (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (hs : 0 < s) :
    (∫ y, ∫ z in Ioi (0:ℝ), {z | 0 < Cut.J a d (exp (-kill a d*s)*M s y μ) z}.indicator
      (fun _ => (1:ℝ)) z ∂nu a) = initialRate a d μ s := by
  have he y := (effective_integrals ha hd (mul_nonneg (exp_pos (-kill a d*s)).le (M_nn hs y μ))).2.2.1
  simp_rw [he]
  rw [integral_const_mul,integral_const_mul,(show (∫ y, M s y μ) = mass μ from
    (Physical.state_slice hs μ).2),initialRate]
  ring

lemma rate_integrable (a d : ℝ) (μ : SPDE.State) (T : ℝ) :
    IntegrableOn (initialRate a d μ) (Ioc 0 T) := by
  have hc : Continuous (initialRate a d μ) := by unfold initialRate; fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

lemma initialRate_le (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (hs : 0 ≤ s) : initialRate a d μ s ≤ Cut.count a d * mass μ := by
  apply mul_le_mul_of_nonneg_right _ (mass_nn _)
  rw [Cut.count,div_mul_eq_mul_div]
  exact mul_le_of_le_one_right (count_pos ha hd).le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (kill_pos ha hd).le) hs))

end Details

end Manuscript

#print axioms Manuscript.Details.initial_jump_rate
#print axioms Manuscript.Details.rate_integrable
#print axioms Manuscript.Details.initialRate_le

