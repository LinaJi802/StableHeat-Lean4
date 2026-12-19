import checks.ConjugatedEquation
import StableHeat.Spectral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a d : ℝ}

def decayRate (a : ℝ) := ρ a (Lambda a)
def errorRate (a : ℝ) := (a-1)*decayRate a

lemma decay_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < decayRate a := by
  have h := (Lambda_bounds ha).1
  unfold γ at h
  unfold decayRate ρ
  linarith

lemma error_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < errorRate a :=
  mul_pos (sub_pos.mpr ha.1) (decay_pos ha)

/-- Use the already proved point-source comparison, with arbitrary
Gaussian exponent below 1/2, to recover the logarithmic-time estimates. -/
theorem deficit_decay (ha : a ∈ Ioo (1:ℝ) 2) (hd : d < 1/2) :
    ∃ C > 0, ∀ l x, 0 ≤ deficit a l x ∧
      deficit a l x ≤ C * exp (-decayRate a*l) * exp (-d*x^2) := by
  obtain ⟨C,hC,h⟩ := point_deficit ha hd
  refine ⟨C,hC,?_⟩
  intro l x
  have e : (exp (l*γ a))^(-q a (Lambda a)) = exp (-decayRate a*l) := by
    rw [← exp_mul]
    congr 1
    unfold decayRate
    linear_combination -l*gamma_q (l := Lambda a) ha
  rw [← e]
  exact h _ (exp_pos _) x

lemma step_error_decay (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ l x, 0 ≤ remainder a l x ∧
      remainder a l x ≤ B*exp (-errorRate a*l) := by
  obtain ⟨C,hC,h⟩ := deficit_decay ha (d := 0) (by norm_num)
  refine ⟨C^(a-1),rpow_pos_of_pos hC _,?_⟩
  intro l x
  obtain ⟨hn,he⟩ := h l x
  simp only [neg_zero,zero_mul,exp_zero,mul_one] at he
  obtain ⟨h₁,h₂⟩ := remainder_estimate ha l x
  refine ⟨h₁,(h₂.trans (rpow_le_rpow hn he (sub_nonneg.mpr ha.1.le))).trans_eq ?_⟩
  rw [mul_rpow hC.le (exp_pos _).le,← exp_mul,errorRate]
  congr 2
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.decay_pos
#print axioms Manuscript.Details.deficit_decay
#print axioms Manuscript.Details.step_error_decay

