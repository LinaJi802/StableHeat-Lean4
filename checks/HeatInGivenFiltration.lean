import checks.ConfigCondition

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]

variable {A : Set Ω} {D : Set (Measure StableHeat.Mark)} {Z : World → ℝ}


open Heat
variable {f : ℝ → ℝ}

lemma rain_eval_int (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) (hf : BB f) :
    Integrable (fun w => SPDE.eval (R.path d μ t w) f) P :=
  R.config_law.integrable_comp_of_integrable (evaluation_from_tail ha hd μ ht hf)

lemma rain_heat_set (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) (hA : MeasurableSet[ℱ s] A) :
    (∫ w in A, SPDE.eval (R.path d μ t w) f ∂P) =
      ∫ w in A, SPDE.eval (R.path d μ s w) (Heat.P (t-s) f) ∂P := by
  let U := fun w => SPDE.eval (Cut.state a d μ t w) f
  let V := fun w => SPDE.eval (Cut.state a d μ s w) (Heat.P (t-s) f)
  have hu := evaluation_from_tail ha hd μ (hs.trans hst) hf
  have hv := evaluation_from_tail ha hd μ hs (hf.propagate (t-s))
  have hm : Measurable (fun w => U w - V w) :=
    ((SPDE.eval_meas hf).comp (Cut.mstate a d μ measurable_const measurable_id')).sub
      ((SPDE.eval_meas (hf.propagate (t-s))).comp (Cut.mstate a d μ measurable_const measurable_id'))
  apply sub_eq_zero.mp
  rw [← integral_sub (rain_eval_int R ha hd μ (hs.trans hst) hf).integrableOn
    (rain_eval_int R ha hd μ hs (hf.propagate (t-s))).integrableOn]
  refine conditional_lift R hs hm (hu.sub hv) (fun D hD => ?_) hA
  exact (integral_sub hu.integrableOn hv.integrableOn).trans
    (sub_eq_zero.mpr (heat_after_stopping ha hd μ hs hst hf hD))

/-- The same identity holds in the filtration of every prescribed noise. -/
theorem heat_given (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hf : BB f) :
    P[(fun w => SPDE.eval (R.path d μ t w) f) | ℱ s] =ᵐ[P]
      fun w => SPDE.eval (R.path d μ s w) (Heat.P (t-s) f) := by
  have hm := (SPDE.eval_meas (hf.propagate (t-s))).comp
    ((Cut.adapted a d μ s).comp (R.config_adapted s))
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (rain_eval_int R ha hd μ (hs.trans hst) hf)
    (fun _ _ _ => (rain_eval_int R ha hd μ hs (hf.propagate (t-s))).integrableOn)
    (fun _ hA _ => (rain_heat_set R ha hd μ hs hst hf hA).symm)
    hm.aestronglyMeasurable).symm

end Details

end Manuscript

#print axioms Manuscript.Details.rain_eval_int
#print axioms Manuscript.Details.rain_heat_set
#print axioms Manuscript.Details.heat_given

