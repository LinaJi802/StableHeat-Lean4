import checks.ScanDecoder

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
structure Stream (m : Measure Mark) (D : Set Mark) : Prop where
  simple : ∀ᵐ p ∂m, m {p} = 1 ∧ m (level p.1) = 1
  finite : ∀ t : ℝ, m (D ∩ {p : Mark | p.1 ∈ Ioc 0 t}) < ∞

def Selected (m : Measure Mark) (D : Set Mark) (p : Mark) :=
  p ∈ D ∧ 0 < p.1 ∧ m {p} = 1

def Earliest (m : Measure Mark) (D : Set Mark) (p : Mark) :=
  Selected m D p ∧ ∀ q, Selected m D q → p.1 ≤ q.1

lemma Stream.unique (h : Stream m D) (hp : Selected m D p) (hq : Selected m D q)
    (he : p.1 = q.1) : p = q := by
  have hs : m (level p.1) = 1 := by
    by_contra hn
    have ht := measure_mono_null (singleton_subset_iff.mpr (show ¬(m {p} = 1 ∧ m (level p.1) = 1)
      from fun hi => hn hi.2)) (ae_iff.mp h.simple)
    exact one_ne_zero (hp.2.2.symm.trans ht)
  exact Selection.distinct_time hp.2.2 hq.2.2 hs he

lemma Stream.locally_finite (h : Stream m D) (t : ℝ) :
    {p : Mark | Selected m D p ∧ p.1 ≤ t}.Finite :=
  (finite_atoms (h.finite t)).subset fun _ hp =>
    ⟨⟨hp.1.1,hp.1.2.1,hp.2⟩,hp.1.2.2⟩

lemma point_minimum {S : Set Mark} (hf : S.Finite) (hs : S.Nonempty) :
    ∃ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨p,hp,hb⟩ := hf.toFinset.exists_min_image (·.1) ⟨q,hf.mem_toFinset.mpr hq⟩
  exact ⟨p,hf.mem_toFinset.mp hp,fun r hr => hb r (hf.mem_toFinset.mpr hr)⟩

lemma Stream.first (h : Stream m D) (ho : ∃ p, Selected m D p) :
    ∃! p, Earliest m D p := by
  obtain ⟨q,hq⟩ := ho
  let S := {p : Mark | Selected m D p ∧ p.1 ≤ q.1}
  obtain ⟨p,hp,hb⟩ := point_minimum (h.locally_finite q.1)
    (show S.Nonempty from ⟨q,hq,le_rfl⟩)
  have he : Earliest m D p := by
    refine ⟨hp.1,fun r hr => ?_⟩
    rcases le_total r.1 q.1 with hi|hi
    · exact hb r ⟨hr,hi⟩
    exact hp.2.trans hi
  exact ⟨p,he,fun r hr => h.unique hr.1 he.1 ((hr.2 p he.1).antisymm (he.2 r hr.1))⟩

lemma Stream.scan_ne_zero (h : Stream m D) (t : ℚ) (i : Questions) :
    scans D m t i ≠ 0 ↔
      ∃ p, Selected m D p ∧ p.1 ≤ (t:ℝ) ∧ (i.2:ℝ) ≤ coord p i.1 := by
  constructor
  · intro he
    by_contra! hn
    apply he
    refine measure_mono_null ?_ (ae_iff.mp h.simple)
    intro p hp hg
    exact (hn p ⟨hp.1,hp.2.1.1,hg.1⟩ hp.2.1.2).not_ge hp.2.2
  · rintro ⟨p,hp,ht,hi⟩ he
    change m (D ∩ rectangle t i) = 0 at he
    exact one_ne_zero (hp.2.2.symm.trans (measure_mono_null (singleton_subset_iff.mpr
      (show p ∈ D ∩ rectangle t i from ⟨hp.1,⟨hp.2.1,ht⟩,hi⟩)) he))

lemma Stream.any (h : Stream m D) (t : ℚ) :
    scans D m t (3,0) ≠ 0 ↔ ∃ p, Selected m D p ∧ p.1 ≤ (t:ℝ) := by
  simp [h.scan_ne_zero,coord]

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Stream.unique
#print axioms Manuscript.Details.FindMark.Stream.locally_finite
#print axioms Manuscript.Details.FindMark.point_minimum
#print axioms Manuscript.Details.FindMark.Stream.first
#print axioms Manuscript.Details.FindMark.Stream.scan_ne_zero
#print axioms Manuscript.Details.FindMark.Stream.any

