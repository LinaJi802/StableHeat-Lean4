import checks.ScanLimit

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
namespace Run
variable (H : Run a d F μ ω)
include H

lemma finds (hp : Selected (N ω) (actual a d F μ ω) p) :
    entry a d F μ ω (lookup a d F μ ω p.1) = p := by
  have he := H.no_skip hp (lookup_start a d F μ ω hp.2.1)
  exact H.seen.unique (H.listed he.1) hp (he.2.antisymm ((H.hit p.1).resolve_left he.1.not_ge))

theorem enumeration (p : Mark) :
    Selected (N ω) (actual a d F μ ω) p ↔
      0 < p.1 ∧ ∃! n, entry a d F μ ω n = p := by
  constructor
  · intro hp
    have ht := H.finds hp
    refine ⟨hp.2.1,_,ht,fun n hn => ?_⟩
    have hi := H.listed_pos (show Selected (N ω) (actual a d F μ ω) (entry a d F μ ω n)
      by rwa [hn])
    have hj := H.listed_pos (show Selected (N ω) (actual a d F μ ω)
      (entry a d F μ ω (lookup a d F μ ω p.1)) by rwa [ht])
    rcases lt_trichotomy n (lookup a d F μ ω p.1) with h|h|h
    · exact ((ordered h hj).ne (congrArg Prod.fst (hn.trans ht.symm))).elim
    · exact h
    exact ((ordered h hi).ne (congrArg Prod.fst (ht.trans hn.symm))).elim
  rintro ⟨ht,n,hn,_⟩
  subst p
  rcases H.alternatives n with h|h
  · exact (ht.ne (congrArg Prod.fst h.1).symm).elim
  exact ⟨h.1.1.1,h.1.2⟩

lemma gap (t) :
    Clear (N ω) (actual a d F μ ω) (clock a d F μ ω (lookup a d F μ ω t)) t := by
  intro q hq hqt
  by_contra! hs
  obtain ⟨hi,hj⟩ := H.no_skip hq hs
  exact hqt.not_ge (((H.hit t).resolve_left hi.not_ge).trans hj)

lemma upto (he : (entry a d F μ ω (lookup a d F μ ω t)).1 ≠ t) :
    ∀ q, Selected (N ω) (actual a d F μ ω) q → q.1 ≤ t →
      q.1 ≤ clock a d F μ ω (lookup a d F μ ω t) := by
  intro q hq hqt
  by_contra! hs
  obtain ⟨hi,hj⟩ := H.no_skip hq hs
  exact he ((hj.trans hqt).antisymm ((H.hit t).resolve_left hi.not_ge))

lemma gap_density (ht : 0 < t) (x) :
    (seed a d (cursor a d F μ ω (lookup a d F μ ω t)).2
      (t-clock a d F μ ω (lookup a d F μ ω t)) x).toReal = density a d μ t ω x := by
  rw [H.agrees,(H.gap t).flow_eq H.ok H.ha H.hd (clock_nonneg _ _ _ _ _ _)
    (lookup_start _ _ _ _ _ ht)]
  rfl

end Run

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Run.finds
#print axioms Manuscript.Details.FindMark.Run.enumeration
#print axioms Manuscript.Details.FindMark.Run.gap
#print axioms Manuscript.Details.FindMark.Run.upto
#print axioms Manuscript.Details.FindMark.Run.gap_density

