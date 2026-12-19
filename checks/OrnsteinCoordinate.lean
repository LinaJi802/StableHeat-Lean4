import StableHeat.Gap.Mehler
import StableHeat.SPDE.Generator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
open Heat
def shrink (t : ℝ) := exp (-t/2)
def spread (t : ℝ) := 1 - shrink t ^ 2
def ou (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := P (spread t) f (shrink t * x)

lemma shrink_pos (t : ℝ) : 0 < shrink t := exp_pos _
lemma spread_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ spread t := by
  have h : shrink t ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact sub_nonneg.mpr (pow_le_one₀ (shrink_pos t).le h)

lemma shrink_add (s t : ℝ) : shrink (s+t) = shrink t * shrink s := by
  rw [shrink,shrink,shrink,← exp_add]
  congr 1
  ring

lemma spread_add (s t : ℝ) : spread (s+t) = shrink t ^ 2 * spread s + spread t := by
  rw [spread,shrink_add,spread,spread]
  ring

lemma ou_zero (f : ℝ → ℝ) : ou 0 f = f := by
  ext x
  simp [ou,shrink,spread,P_zero]

theorem ou_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : BB f) :
    ou s (ou t f) = ou (s+t) f := by
  ext x
  have h := P_scale_space (P (spread t) f) (sq_nonneg (shrink t)) (spread s) (shrink s * x)
  rw [sqrt_sq (shrink_pos t).le,Heat.semigroup hf
    (mul_nonneg (sq_nonneg _) (spread_nn hs)) (spread_nn ht),← spread_add,
    ← mul_assoc,← shrink_add] at h
  exact h

theorem ou_invariant {t : ℝ} (ht : 0 ≤ t) (hf : Integrable f m) :
    Integrable (ou t f) m ∧ (∫ x, ou t f x ∂m) = ∫ x, f x ∂m := by
  have hr := Gap.rotation (spread_nn ht) (show shrink t ^ 2 + spread t = 1 by unfold spread; ring)
  have hi := hr.integrable_comp_of_integrable hf
  refine ⟨hi.integral_prod_left,(integral_prod _ hi).symm.trans ?_⟩
  exact (integral_map hr.measurable.aemeasurable (f := f)
    (by rw [hr.map_eq]; exact hf.aestronglyMeasurable)).symm.trans
    (by rw [hr.map_eq])

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.ou_zero
#print axioms Manuscript.Sobolev.ou_add
#print axioms Manuscript.Sobolev.ou_invariant

