import checks.LogDerivativeBound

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
theorem entry_limit {F : ℝ → ℝ → ℝ} {D : ℝ → Space} {L : Filter ℝ}
    [L.IsCountablyGenerated] (he : ∀ r, ⇑(D r) =ᵐ[m] F r) (hz : ⇑z =ᵐ[m] f)
    (hg : MemLp g 2 m) (hb : ∀ᶠ r in L, ∀ x, |F r x - f x| ≤ g x)
    (hl : ∀ x, Tendsto (fun r => F r x) L (𝓝 (f x))) :
    Tendsto D L (𝓝 z) := by
  have hq : Tendsto (fun r => ∫ x, (F r x - f x)^2 ∂m) L (𝓝 (∫ _x, (0:ℝ) ∂m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => g x ^ 2)
      (Eventually.of_forall fun r => ?_) ?_
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg) ?_
    · have h := ((Lp.memLp (D r)).ae_eq (he r)).sub ((Lp.memLp z).ae_eq hz)
      exact h.aestronglyMeasurable.pow 2
    · filter_upwards [hb] with r h
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x) _
    filter_upwards with x
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using ((hl x).sub_const (f x)).pow 2
  rw [integral_zero] at hq
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hq.eventually (gt_mem_nhds (pow_pos hε 2))] with r hr
  have h := norm_ae ((Lp.coeFn_sub (D r) z).trans ((he r).sub hz))
  simp only [normSq,Pi.sub_apply] at h
  rw [dist_eq_norm]
  change (∫ x, (F r x - f x)^2 ∂m) < ε^2 at hr
  nlinarith only [h,hr,hε]

def state (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) := entry (H_mem ha t)
def tangent (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) := entry (Hdot_mem ha t)
lemma state_ae (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) : ⇑(state ha t) =ᵐ[m] H a t := entry_ae _
lemma tangent_ae (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) : ⇑(tangent ha t) =ᵐ[m] Hdot a t :=
  entry_ae _

end Projection

end Manuscript

#print axioms Manuscript.Projection.entry_limit
#print axioms Manuscript.Projection.state
#print axioms Manuscript.Projection.tangent
#print axioms Manuscript.Projection.state_ae
#print axioms Manuscript.Projection.tangent_ae

