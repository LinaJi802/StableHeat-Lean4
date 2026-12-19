import checks.EnergyEvolution
import checks.PointSourceBarriers
import Mathlib.Topology.UniformSpace.Dini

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
lemma mass_limit (ha : a ∈ Ioo (1:ℝ) 2) : Tendsto (massAt a) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (gamma_pos ha))

lemma deficit_vanishes (ha : a ∈ Ioo (1:ℝ) 2) (x) :
    Tendsto (fun t => deficit a t x) atTop (𝓝 0) := by
  simpa only [sub_self] using!
    ((actual_point_limit ha x).comp (mass_limit ha)).const_sub (StableHeat.F a x)

theorem compact_decay (ha : a ∈ Ioo (1:ℝ) 2) {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn (deficit a) (fun _ => 0) atTop S :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto hS
    (fun t => (deficit_continuous ha t).continuousOn)
    (fun x _ _ _ hst => sub_le_sub_left (step_incr ha hst x).1 _)
    continuousOn_const (fun x _ => deficit_vanishes ha x)

lemma uniform_tail (ha : a ∈ Ioo (1:ℝ) 2) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ t x, R ≤ |x| → deficit a t x < ε := by
  obtain ⟨C,_,h⟩ := explicit_profile_upper ha (d:=1/4) (by constructor <;> norm_num)
  have hc : Tendsto (fun y : ℝ => C * exp (-(1/4)*y^2)) atTop (𝓝 0) := by
    have h' := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop (n:=2) (α:=ℝ) (by decide)).const_mul_atTop (r:=1/4) (by norm_num))
    simpa only [comp_def,mul_zero,neg_mul] using h'.const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hc.eventually (gt_mem_nhds hε))
  refine ⟨R,fun t x hx => ?_⟩
  have he := hR _ hx
  rw [sq_abs] at he
  exact ((sub_le_self _ (step_range ha t x).1).trans (h x)).trans_lt he

theorem uniform_decay (ha : a ∈ Ioo (1:ℝ) 2) :
    TendstoUniformly (deficit a) (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨R,hR⟩ := uniform_tail ha hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (compact_decay ha (isCompact_Icc (a := -R) (b := R))) ε hε] with t ht x
  rcases le_total |x| R with h|h
  · exact ht x (abs_le.mp h)
  rw [dist_comm,Real.dist_eq,sub_zero,abs_of_nonneg (deficit_nonneg ha t x)]
  exact hR _ _ h

end Projection

end Manuscript

#print axioms Manuscript.Projection.mass_limit
#print axioms Manuscript.Projection.deficit_vanishes
#print axioms Manuscript.Projection.compact_decay
#print axioms Manuscript.Projection.uniform_tail
#print axioms Manuscript.Projection.uniform_decay

