import checks.RemainderModulus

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
lemma modulus_zero (ha : a ∈ Ioo (1:ℝ) 2) (s) :
    Tendsto (fun t => modulus a t s) (𝓝 s) (𝓝 0) := by
  have he := (((mass_slope a s).continuousAt.tendsto.sub_const (massAt a s)).abs.mul_const
    Form.Z).rpow_const (p := a-1) (.inr (sub_nonneg.mpr ha.1.le))
  simpa only [sub_self,abs_zero,zero_mul,zero_rpow (sub_pos.mpr ha.1).ne',mul_zero]
    using! he.const_mul a

lemma ordered_modulus (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) :
    dist (maximumError a t) (maximumError a s) ≤ modulus a t s := by
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (max_change ha hst).1),neg_sub]
  exact sub_le_iff_le_add'.mpr (max_change ha hst).2

lemma full_modulus (ha : a ∈ Ioo (1:ℝ) 2) (t s : ℝ) :
    dist (maximumError a t) (maximumError a s) ≤ modulus a t s := by
  rcases le_total s t with h|h
  · exact ordered_modulus ha h
  rw [modulus_symmetric,dist_comm]
  exact ordered_modulus ha h

theorem max_continuous (ha : a ∈ Ioo (1:ℝ) 2) : Continuous (maximumError a) := by
  rw [continuous_iff_continuousAt]
  intro s
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(modulus_zero ha s).eventually (gt_mem_nhds hε)] with t ht
  exact (full_modulus ha t s).trans_lt ht

def accumulated (a t : ℝ) := ∫ v in (0:ℝ)..t, maximumError a v

lemma accumulated_deriv (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) :
    HasDerivAt (accumulated a) (maximumError a t) t :=
  intervalIntegral.integral_hasDerivAt_right ((max_continuous ha).intervalIntegrable _ _)
    ((max_continuous ha).stronglyMeasurableAtFilter _ _) (max_continuous ha).continuousAt

end Projection

end Manuscript

#print axioms Manuscript.Projection.modulus_zero
#print axioms Manuscript.Projection.ordered_modulus
#print axioms Manuscript.Projection.full_modulus
#print axioms Manuscript.Projection.max_continuous
#print axioms Manuscript.Projection.accumulated
#print axioms Manuscript.Projection.accumulated_deriv

