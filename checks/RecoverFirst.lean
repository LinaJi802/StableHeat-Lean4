import checks.MarkStream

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
lemma Stream.restrict (h : Stream m D) (hf : F ⊆ D) : Stream m F :=
  ⟨h.simple,fun t => (measure_mono (inter_subset_inter_left _ hf)).trans_lt (h.finite t)⟩

lemma Stream.detect (h : Stream m D) :
    scans D m ∈ detected ↔ ∃ p, Selected m D p := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨p,hp,_⟩ := (h.any _).mp ht
    exact ⟨p,hp⟩
  rintro ⟨p,hp⟩
  obtain ⟨t,ht,_⟩ := exists_rat_btwn (lt_add_one p.1)
  exact ⟨t,(h.any _).mpr ⟨p,hp,ht.le⟩⟩

lemma Stream.isolate (h : Stream m D) (hp : Earliest m D p) :
    ∃ t : ℚ, p.1 < (t:ℝ) ∧ ∀ q, Selected m D q → q.1 ≤ (t:ℝ) → q = p := by
  let W := D ∩ later p.1
  have hh := h.restrict (show W ⊆ D from inter_subset_left)
  obtain ⟨r,hr,hb⟩ : ∃ r > p.1, ∀ q, Selected m W q → r ≤ q.1 := by
    by_cases he : ∃ q, Selected m W q
    · obtain ⟨q,hq,_⟩ := hh.first he
      exact ⟨q.1,(later_iff _ _).mp hq.1.1.2,hq.2⟩
    · exact ⟨_,lt_add_one _,fun q hq => (he ⟨q,hq⟩).elim⟩
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hr
  refine ⟨t,ht,fun q hq hqt => ?_⟩
  rcases (hp.2 q hq).eq_or_lt with he|he
  · exact h.unique hq hp.1 he.symm
  exact (ht'.not_ge ((hb q ⟨⟨hq.1,(later_iff _ _).mpr he⟩,hq.2⟩).trans hqt)).elim

/-- Counts up to rational times with rational coordinate cuts determine the
    complete first selected mark and not just its time coordinate. -/
theorem Stream.read (h : Stream m D) (hp : Earliest m D p) :
    readPoint (scans D m) = p := by
  apply readPoint_eq (h.detect.mpr ⟨p,hp.1⟩)
  intro i
  constructor
  · rintro ⟨t,ht,hi⟩
    obtain ⟨q,hq,hqt⟩ := (h.any _).mp ht
    exact lt_of_not_ge (fun hg => ((h.scan_ne_zero t i).mpr
      ⟨p,hp.1,(hp.2 q hq).trans hqt,hg⟩) hi)
  intro hi
  obtain ⟨t,ht,hu⟩ := h.isolate hp
  refine ⟨t,(h.any _).mpr ⟨p,hp.1,ht.le⟩,?_⟩
  by_contra he
  obtain ⟨q,hq,hr,hc⟩ := (h.scan_ne_zero t i).mp he
  rw [hu q hq hr] at hc
  exact hi.not_ge hc

theorem Stream.recovers (h : Stream m D) :
    (scans D m ∉ detected ∧ readPoint (scans D m) = (0,0,0) ∧ ¬∃ p, Selected m D p) ∨
    (scans D m ∈ detected ∧ Earliest m D (readPoint (scans D m))) := by
  by_cases hi : scans D m ∈ detected
  · obtain ⟨p,hp,_⟩ := h.first (h.detect.mp hi)
    exact Or.inr ⟨hi,by rwa [h.read hp]⟩
  exact Or.inl ⟨hi,readPoint_empty hi,mt h.detect.mpr hi⟩

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Stream.restrict
#print axioms Manuscript.Details.FindMark.Stream.detect
#print axioms Manuscript.Details.FindMark.Stream.isolate
#print axioms Manuscript.Details.FindMark.Stream.read
#print axioms Manuscript.Details.FindMark.Stream.recovers

