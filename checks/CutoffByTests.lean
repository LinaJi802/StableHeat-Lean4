import checks.CutoffBorelLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}
open Cut
variable {n k : ℕ}

open Heat
variable {f g : ℝ → ℝ}


lemma cutoff_backward (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s)
    (hst : s ≤ t) (hc : Continuous f) (hb : ∀ x, |f x| ≤ C)
    (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, SPDE.eval (state a d μ t w) f ∂base a) =
      ∫ w in A, SPDE.eval (state a d μ s w) (P (t-s) f) ∂base a := by
  have hf : BB f := ⟨hc.measurable, C, hb⟩
  have hm := back_meas hc.measurable t
  have hi := reward_aware ha hd μ hs hst hm (fun r => P_bound hb (t-r))
  have he : (fun w => SPDE.eval (state a d μ t w) f -
      SPDE.eval (state a d μ s w) (P (t-s) f)) =ᵐ[base a]
      centered a (reward a d μ s t (backwards t f)) := by
    filter_upwards [moving_equation ha hd μ hs hst (Moving.backward hf t) hm
      (fun r => P_bound hb (t-r))] with w hw
    simpa only [backwards,sub_self,P_zero,SPDE.eval,integral_zero,sub_zero] using! hw
  apply sub_eq_zero.mp
  rw [← integral_sub (evaluation_from_tail ha hd μ (hs.trans hst) hf).integrableOn
      (evaluation_from_tail ha hd μ hs (hf.propagate _)).integrableOn,
    integral_congr_ae (ae_restrict_of_ae he)]
  exact hi.conditional (fun _ _ hp => ite_eq_right fun h => h.1.not_ge hp) hA

lemma cutoff_heat_data (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s)
    (hst : s ≤ t) (hf : Data f) (hA : MeasurableSet[flow a s] A) :
    (∫ w in A, SPDE.eval (state a d μ t w) f ∂base a) =
      ∫ w in A, SPDE.eval (state a d μ s w) (P (t-s) f) ∂base a := by
  refine Data.induction (R := fun g => (∫ w in A, SPDE.eval (state a d μ t w) g ∂base a) =
    ∫ w in A, SPDE.eval (state a d μ s w) (P (t-s) g) ∂base a) ?_ ?_ hf
  · intro g hg hc
    obtain ⟨_,hb⟩ := hg.bound
    exact cutoff_backward ha hd μ hs hst hc hb hA
  · intro w ψ D hw _ hb hl ih
    have h₁ := cutoff_borel_limit ha hd μ (hs.trans hst) A hw hb hl
    have h₂ := cutoff_borel_limit ha hd μ hs A (fun n => (hw n).propagate (t-s))
      (fun n => P_bound (hb n) (t-s)) (heat_eval_limit hw hb hl (t-s))
    exact tendsto_nhds_unique (h₁.congr' (.of_forall ih)) h₂

end Details

end Manuscript

#print axioms Manuscript.Details.cutoff_backward
#print axioms Manuscript.Details.cutoff_heat_data

