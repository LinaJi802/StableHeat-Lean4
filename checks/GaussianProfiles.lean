import checks.GeometricIntegrals
import checks.BothKernels

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

lemma two_upper {B : ℝ} (hb : 0 < B) :
    ∃ C > 0, ∀ x : ℝ, B*exp (-(3/8)*x^2) ≤ C*K 2 x :=
  Both.K_upper hb (fun _ => le_rfl)

theorem profile_38 (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ c > 0, ∃ B > 0, ∃ C > 0, ∀ z,
    c*K 1 z ≤ F a z ∧ F a z ≤ B*exp (-(3/8)*z^2) ∧
    B*exp (-(3/8)*z^2) ≤ C*K 2 z := by
  obtain ⟨B,hB,h⟩ := (spectral.1 a ha).upper_bound (3/8) (by norm_num) (by norm_num)
  obtain ⟨C,hC,h'⟩ := two_upper hB
  exact ⟨_,Both.lowerF_pos ha,_,hB,_,hC,fun x => ⟨Both.F_lower ha x,h x,h' x⟩⟩

/-- The δ=1/8 conclusion in the text follows from the proved Gaussian
bound, without an external spectral estimate. -/
theorem eigen_18 (E : Geometric.Ground a) :
    ∃ B > 0, ∀ x : ℝ, E.unit x ≤ B*exp (x^2/8) := by
  obtain ⟨B,hB,h⟩ := G_gaussian E (d := 3/8) (by norm_num) (by norm_num)
  refine ⟨B,hB,fun x => ?_⟩
  apply le_of_mul_le_mul_left _ (weight_pos x)
  apply (h x).trans_eq
  rw [mul_left_comm,weight,← exp_add]
  congr 2
  ring

theorem density_38 (E : Geometric.Ground a) :
    ∃ B > 0, ∃ C > 0, ∀ z,
      G E z = exp (-(z^2)/2)*E.unit z ∧
      G E z ≤ B*exp (-(3/8)*z^2) ∧ B*exp (-(3/8)*z^2) ≤ C*K 2 z := by
  obtain ⟨B,hB,h⟩ := eigen_18 E
  obtain ⟨C,hC,h'⟩ := two_upper hB
  refine ⟨B,hB,C,hC,fun x => ⟨rfl,?_,h' x⟩⟩
  apply (mul_le_mul_of_nonneg_left (h x) (weight_pos x).le).trans_eq
  rw [mul_left_comm (weight x),weight,← exp_add]
  congr 2
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.profile_38
#print axioms Manuscript.Details.eigen_18
#print axioms Manuscript.Details.density_38

