import checks.PrefixRules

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
namespace FindMark
variable {D F : Set Mark} {m : Measure Mark} {p q : Mark}
variable {n k i j : ℕ} {E : Type*} [MeasurableSpace E] {V : E → State}
  {W : E → World} {L : E → ℝ × State} {σ : E → ℝ}

def inclusive (t) := partOf (later t)ᶜ

lemma inclusive_meas (ht : Measurable σ) (hw : Measurable W) :
    Measurable (fun e => inclusive (σ e) (W e)) := by
  refine Measurable.of_eval fun i => Measurable.subtype_mk
    (Measure.measurable_of_measurable_coe _ fun A hA => ?_)
  change Measurable (fun e => (W e i : Measure Mark).restrict (later (σ e))ᶜ A)
  simp_rw [Measure.restrict_apply hA,← lintegral_indicator_one (hA.inter (later_meas (σ _)).compl)]
  refine mbin ((measurable_pi_apply i).comp hw)
    (F := fun e => (A ∩ (later (σ e))ᶜ).indicator 1) ?_
  have hh : MeasurableSet {z : E × Mark | z.2 ∈ A ∩ (later (σ z.1))ᶜ} := by
    simp only [mem_inter_iff,mem_compl_iff,later_iff,not_lt]
    exact (measurable_snd hA).inter (measurableSet_le measurable_snd.fst (ht.comp measurable_fst))
  exact measurable_one.indicator hh

lemma inclusive_adapted (a t) : Measurable[flow a t] (inclusive t) := by
  refine past_map (inclusive_meas measurable_const measurable_id') ?_
  intro w p hp
  funext i
  apply FiniteMeasure.toMeasure_injective
  let j := spanningSetsIndex (intensity a) p
  change ((update w j (put (w j) p) i : Measure Mark).restrict (later t)ᶜ) =
    (w i : Measure Mark).restrict (later t)ᶜ
  by_cases h : i = j
  · subst i
    rw [update_self]
    change ((w j : Measure Mark) + Measure.dirac p).restrict (later t)ᶜ = _
    ext A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA,add_apply,
      Measure.dirac_apply' _ (hA.inter (later_meas t).compl),indicator_of_notMem
        (show p ∉ A ∩ (later t)ᶜ from fun h => h.2 ((later_iff _ _).mpr hp)),add_zero]
  rw [update_of_ne h]

lemma inclusive_state (a d μ t w) :
    state a d μ t (inclusive t w) = state a d μ t w := by
  apply congrArg trimState
  ext A hA
  rw [rawState_apply _ _ _ _ _ hA,rawState_apply _ _ _ _ _ hA,inclusive,
    partOf_N (later_meas _).compl,← lintegral_indicator (later_meas t).compl]
  congr 1
  refine lintegral_congr fun p => ?_
  by_cases h : p ∈ (later t)ᶜ
  · rw [indicator_of_mem h]
    simp only [response,bill_segment (through_segment _) h]
  rw [indicator_of_notMem h,response,ite_eq_right (show p.1 ∉ Ioc 0 t from
    fun hp => h (fun hq => ((later_iff _ _).mp hq).not_ge hp.2))]
  rfl

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.inclusive_meas
#print axioms Manuscript.Details.FindMark.inclusive_adapted
#print axioms Manuscript.Details.FindMark.inclusive_state

