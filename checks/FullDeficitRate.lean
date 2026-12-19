import checks.WeightedDeficit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Form
variable {a : ℝ}

/-- Full L² estimate on the whole logarithmic time axis. -/
theorem norm_decay (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∀ l : ℝ, MemLp (conjugate (deficit a l)) 2 (gaussianReal 0 1) ∧
      √(squareNorm a l) ≤ C*exp (-decayRate a*l) := by
  obtain ⟨B,hB,h⟩ := deficit_decay ha (d:=3/8) (by norm_num)
  let J := Form.Z * ∫ x : ℝ, exp (-(1/4)*x^2)
  have hn : 0 ≤ J := mul_nonneg Form.Z_pos.le (integral_nonneg fun _ => (exp_pos _).le)
  refine ⟨(√J+1)*B,by positivity,?_⟩
  intro l
  obtain ⟨hi,he⟩ := weighted_square (l := l) (B:=B*exp (-decayRate a*l)) ha fun x => (h l x).2
  refine ⟨hi,(sqrt_le_sqrt he).trans ?_⟩
  rw [sqrt_mul hn,sqrt_sq (by positivity : 0 ≤ B*exp (-decayRate a*l)),mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

lemma accumulated_error (ha : a ∈ Ioo (1:ℝ) 2) (l : ℝ) :
    (0 ≤ ∫ r in Ioc 0 l, maximumError a r) ∧
    (∫ r in Ioc 0 l, maximumError a r) ≤ ∫ r in Ioi 0, maximumError a r := by
  obtain ⟨hn,_⟩ := uniform_error ha
  exact ⟨integral_nonneg hn, setIntegral_mono_set (error_integrable ha)
    (ae_of_all _ hn) (Eventually.of_forall fun _ h => h.1)⟩

/-- Lines 655–659. The two inequalities allow different constants. -/
theorem gronwall_bounds (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∃ B > 0, ∀ l ≥ 0,
      √(squareNorm a l) ≤ C*exp (-decayRate a*l+∫ r in Ioc 0 l, maximumError a r) ∧
      C*exp (-decayRate a*l+∫ r in Ioc 0 l, maximumError a r) ≤ B*exp (-decayRate a*l/2) := by
  obtain ⟨C,hC,h⟩ := norm_decay ha
  refine ⟨C,hC,C*exp (∫ r in Ioi 0, maximumError a r),by positivity,?_⟩
  intro l hl
  obtain ⟨hi,he⟩ := accumulated_error ha l
  refine ⟨(h l).2.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (le_add_of_nonneg_right hi)) hC.le),?_⟩
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_nonneg (decay_pos ha).le hl,he])) hC.le

end Details

end Manuscript

#print axioms Manuscript.Details.norm_decay
#print axioms Manuscript.Details.accumulated_error
#print axioms Manuscript.Details.gronwall_bounds

