import checks.ConcreteGapStatement
import checks.FixedWindowProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Replacement
open StableHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {a d s t T : ℝ} {μ : State} {X : Path Ω} {v : Density Ω} {N : Ω → Measure Mark}
  {R : HalfLine.Rain a P 𝓕} {φ : ℝ → ℝ} {I J : Process Ω}
variable [IsProbabilityMeasure P]

lemma profile_eq : profile = Mesh.winTest 1 := by
  unfold Mesh.winTest
  norm_num
  rfl

theorem profile_facts : ProfileFacts := by
  have ht : SPDE.Test profile := profile_eq.symm ▸ Mesh.win_valid 1
  refine ⟨ht.1,ht.2,?_,?_,?_,?_⟩
  · rw [profile_eq]
    exact Mesh.win_norm 1
  · rw [profile_eq]
    exact Mesh.win_bounds 1
  · intro x hx
    exact SPDE.cutoff_one (by norm_num : (0:ℝ) < 2) hx
  intro x hx
  change SPDE.bump (x/2) = 0
  apply SPDE.bump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (show (2:ℝ)*2 ≤ 4 by norm_num).trans hx

lemma printed_point (d : ℝ) :
    printed (3/2) d (1/1000000) atom profile = (2 / √π) * (1/1000000) * √d := by
  have hc : C (3/2) = 2 / √π := Mesh.half_error
  have hm : (atom.mass : ℝ) = 1 := Mesh.mass_point_initial
  rw [printed,hc,profile_facts.2.2.1,hm,one_pow,mul_one,mul_one,
    show (2:ℝ) - 3/2 = 1/2 by norm_num,← Real.sqrt_eq_rpow]

end Replacement

end Manuscript

#print axioms Manuscript.Replacement.profile_eq
#print axioms Manuscript.Replacement.profile_facts
#print axioms Manuscript.Replacement.printed_point

