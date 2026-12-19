import checks.LogEvolution
import checks.SharpChord
import checks.TwoProfiles

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Shooting

variable {a : ℝ}

def remainder (a l x : ℝ) :=
  StableHeat.W a x - Mix.slope a (stepU a l x) (StableHeat.F a x)

theorem step_range (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    0 ≤ stepU a l x ∧ stepU a l x ≤ StableHeat.F a x := by
  have hp := (exp_pos (l*γ a)).le
  refine ⟨(V_mild ha (Free.of_point hp)).nn 1 zero_lt_one x,?_⟩
  rw [F_eq ha]
  simpa [stepU] using (canonical a ha).dominates (canonical_even ha) hp zero_lt_one x

theorem remainder_formula (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    remainder a l x = if StableHeat.F a x = stepU a l x then 0 else
       a * StableHeat.F a x ^ (a-1) -
        (StableHeat.F a x ^ a - stepU a l x ^ a) / deficit a l x := by
  obtain ⟨h₁,h₂⟩ := step_range ha l x
  unfold remainder StableHeat.W deficit
  split
  · next h => rw [h,Mix.slope_self,sub_self]
  · next h => rw [← Mix.slope_id ha h₁ h₂,mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]

theorem remainder_estimate (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    0 ≤ remainder a l x ∧ remainder a l x ≤ deficit a l x ^ (a-1) :=
  chord_error ha (step_range ha l x).1 (step_range ha l x).2

lemma step_linearization (ha : a ∈ Ioo (1:ℝ) 2) (l x : ℝ) :
    (StableHeat.W a x - remainder a l x)*deficit a l x =
      StableHeat.F a x ^ a - stepU a l x ^ a := by
  rw [remainder,sub_sub_cancel]
  exact Mix.slope_id ha (step_range ha l x).1 (step_range ha l x).2

end Details

end Manuscript

#print axioms Manuscript.Details.step_range
#print axioms Manuscript.Details.remainder_formula
#print axioms Manuscript.Details.remainder_estimate
#print axioms Manuscript.Details.step_linearization

