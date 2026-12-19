import checks.LogSpatialFields

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
def forcingCap (a x : ℝ) := StableHeat.W a 0 * conjugate (StableHeat.F a) x

lemma pert_cap (ha : a ∈ Ioo (1:ℝ) 2) (t x) : |perturbation a t x| ≤ forcingCap a x := by
  rw [perturbation,abs_mul,abs_of_nonneg (H_bounds ha t x).1]
  exact mul_le_mul (error_cap ha t x) (H_bounds ha t x).2 (H_bounds ha t x).1
    (Sobolev.potential_pos ha 0).le

lemma pert_mem (ha : a ∈ Ioo (1:ℝ) 2) (t) : MemLp (perturbation a t) 2 m := by
  apply ((envelope_mem ha).const_mul (StableHeat.W a 0)).mono'
    (pert_continuous ha t).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact pert_cap ha t x

def forcing (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) := entry (pert_mem ha t)

lemma forcing_ae (ha : a ∈ Ioo (1:ℝ) 2) (t) : ⇑(forcing ha t) =ᵐ[m] perturbation a t :=
  entry_ae _

theorem forcing_continuous (ha : a ∈ Ioo (1:ℝ) 2) : Continuous (forcing ha) := by
  have hg : MemLp (forcingCap a) 2 m := (envelope_mem ha).const_mul _
  refine continuous_iff_continuousAt.mpr fun t => entry_limit (forcing_ae ha)
    (forcing_ae ha t) (hg.add hg) ?_ ?_
  · exact Eventually.of_forall fun s x =>
      (abs_sub _ _).trans (add_le_add (pert_cap ha s x) (pert_cap ha t x))
  intro x
  exact ((error_continuous ha x).tendsto t).mul (H_deriv ha t x).continuousAt.tendsto

lemma killed_H (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    killed a (H a t) = fun x => γ a * H a t x + perturbation a t x - Hdot a t x := by
  ext x
  unfold perturbation
  linarith only [H_equation ha t x]

lemma killed_H_mem (ha : a ∈ Ioo (1:ℝ) 2) (t) : MemLp (killed a (H a t)) 2 m := by
  rw [killed_H ha t]
  exact (((H_mem ha t).const_mul (γ a)).add (pert_mem ha t)).sub (Hdot_mem ha t)

lemma killed_H_cont (ha : a ∈ Ioo (1:ℝ) 2) (t) : Continuous (killed a (H a t)) := by
  rw [killed_H ha t]
  exact ((continuous_const.mul (H_diff ha t).continuous).add (pert_continuous ha t)).sub
    (Hdot_continuous ha t)

end Projection

end Manuscript

#print axioms Manuscript.Projection.pert_cap
#print axioms Manuscript.Projection.pert_mem
#print axioms Manuscript.Projection.forcing
#print axioms Manuscript.Projection.forcing_ae
#print axioms Manuscript.Projection.forcing_continuous
#print axioms Manuscript.Projection.killed_H
#print axioms Manuscript.Projection.killed_H_mem
#print axioms Manuscript.Projection.killed_H_cont

