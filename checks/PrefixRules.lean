import checks.ScansBorel
import StableHeat.Picard.Predictable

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
def initialSegment (D : Set Mark) : Prop :=
  ∀ p ∈ D, ∀ q : Mark, q.1 ≤ p.1 → q ∈ D

def partOf (D : Set Mark) (w : World) : World :=
  fun n => ⟨(w n : Measure Mark).restrict D,inferInstance⟩

lemma history_segment (t) : initialSegment (pastSet t) :=
  fun _ hp _ he => he.trans_lt hp

lemma through_segment (t) : initialSegment (later t)ᶜ := by
  intro p hp q hq h
  exact hp ((later_iff _ _).mpr (((later_iff _ _).mp h).trans_le hq))

lemma partOf_N (hD : MeasurableSet D) (w) : N (partOf D w) = (N w).restrict D :=
  (Measure.restrict_sum _ hD).symm

lemma history_segment_eq (ht : pastSet t ⊆ D) (ω) :
    history t (partOf D ω) = history t ω := by
  funext i
  apply FiniteMeasure.toMeasure_injective
  exact Measure.restrict_restrict_of_subset ht

lemma limit_segment (ht : pastSet t ⊆ D) (a d μ ω x) :
    limit a d μ (partOf D ω) t x = limit a d μ ω t x := by
  rw [← history_limit _ _ _ _ (partOf D ω),history_segment_eq ht,history_limit]

lemma bill_segment (hi : initialSegment D) (hp : p ∈ D) (a d μ ω) :
    bill a d μ (partOf D ω) p = bill a d μ ω p := by
  have ht : pastSet p.1 ⊆ D := fun q hq => hi p hp q (le_of_lt hq)
  rw [bill,pay,limit_segment ht]
  rfl

lemma good_segment (h : Good a d μ ω) (hD : MeasurableSet D) (hi : initialSegment D) :
    Good a d μ (partOf D ω) := by
  constructor
  · rw [partOf_N hD]
    filter_upwards [ae_restrict_of_ae h.marks,ae_restrict_mem hD] with p hp hd
    have h₁ : ({p} : Set Mark) ⊆ D := singleton_subset_iff.mpr hd
    have h₂ : level p.1 ⊆ D := fun q hq => hi p hd q (le_of_eq hq)
    have h₃ : pastSet p.1 ⊆ D := fun q hq => hi p hd q (le_of_lt hq)
    rw [Measure.restrict_apply' hD,Measure.restrict_apply' hD,
      inter_eq_self_of_subset_left h₁,inter_eq_self_of_subset_left h₂,limit_segment h₃]
    exact hp
  · intro T
    rw [partOf_N hD,Measure.restrict_apply' hD]
    refine (measure_mono ?_).trans_lt (h.finite T)
    rintro p ⟨hp,hd⟩
    exact ⟨hp.1,by rw [← bill_segment hi hd]; exact hp.2⟩

lemma Run.segment (H : Run a d F μ ω) (hD : MeasurableSet D) (hi : initialSegment D) :
    Run a d F μ (partOf D ω) := by
  have hh := good_segment H.ok hD hi
  refine ⟨H.ha,H.hd,hh,hh.marks.mono (fun _ h => h.2.1),fun t => ?_⟩
  rw [partOf_N hD,Measure.restrict_apply' hD]
  refine (measure_mono ?_).trans_lt (H.seen.finite t)
  rintro p ⟨⟨hp,hp'⟩,hd⟩
  refine ⟨?_,hp'⟩
  simp only [actual,mem_ofPred_eq,bill_segment hi hd] at hp ⊢
  exact hp

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.history_segment
#print axioms Manuscript.Details.FindMark.through_segment
#print axioms Manuscript.Details.FindMark.partOf_N
#print axioms Manuscript.Details.FindMark.history_segment_eq
#print axioms Manuscript.Details.FindMark.limit_segment
#print axioms Manuscript.Details.FindMark.bill_segment
#print axioms Manuscript.Details.FindMark.good_segment
#print axioms Manuscript.Details.FindMark.Run.segment

