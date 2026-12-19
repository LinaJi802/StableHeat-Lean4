import checks.BoundedMonotoneDrift

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

namespace Rigidity
open Heat StableHeat.Rigidity
variable {a x y t s A B C d b : ℝ} {f g h w u v : ℝ → ℝ}
theorem unique_profile (ha : a ∈ Ioo (1:ℝ) 2) (hf : Solves a f)
    (hc : 0 < C) (hd : 1/4 ≤ d) (hb : ∀ x, f x ≤ C * exp (-d*x^2)) :
    f = StableHeat.F a := by
  obtain ⟨B,_,hB⟩ := explicit_profile_upper ha (d := 1/4) (by norm_num)
  refine positive_unique ha.1 hf (actual ha) (A := C) (B := B) ?_ hB
  intro x
  exact (hb x).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg x))) hc.le)

theorem exists_unique_profile (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃! f : ℝ → ℝ, Solves a f ∧ ∃ C > 0, gaussianBound f C := by
  obtain ⟨C,hC,h⟩ := explicit_profile_upper ha (d := 1/4) (by norm_num)
  refine ⟨StableHeat.F a,⟨actual ha,C,hC,h⟩,?_⟩
  rintro f ⟨hf,B,hB,hb⟩
  exact unique_profile ha hf hB le_rfl hb

end Rigidity

end Details

end Manuscript

#print axioms StableHeat.Rigidity.positive_unique
#print axioms Manuscript.Details.Rigidity.unique_profile
#print axioms Manuscript.Details.Rigidity.exists_unique_profile
