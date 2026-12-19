import checks.QuietGap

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
lemma next_exact (h : Good a d μ ω) (hh : Stream (N ω) (actual a d F μ ω))
    (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : Earliest (N ω) (actual a d F μ ω ∩ later s) p) :
    nextPoint a d F s (state a d μ s ω) ω = p :=
  (hh.restrict ((propose_subset h ha hd hs F).trans inter_subset_left)).read
    (first_proposed h ha hd hs hp)

lemma next_absent (h : Good a d μ ω) (hh : Stream (N ω) (actual a d F μ ω))
    (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hn : ¬∃ p, Selected (N ω) (actual a d F μ ω ∩ later s) p) :
    nextPoint a d F s (state a d μ s ω) ω = (0,0,0) := by
  have he := propose_subset h ha hd hs F
  apply readPoint_empty
  rw [(hh.restrict (he.trans inter_subset_left)).detect]
  rintro ⟨q,hq⟩
  exact hn ⟨q,he hq.1,hq.2⟩

theorem next_cases (h : Good a d μ ω) (hh : Stream (N ω) (actual a d F μ ω))
    (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    let p := nextPoint a d F s (state a d μ s ω) ω
    (p = (0,0,0) ∧ ¬∃ q, Selected (N ω) (actual a d F μ ω ∩ later s) q) ∨
    Earliest (N ω) (actual a d F μ ω ∩ later s) p := by
  by_cases hi : ∃ p, Selected (N ω) (actual a d F μ ω ∩ later s) p
  · obtain ⟨p,hp,_⟩ := (hh.restrict inter_subset_left).first hi
    exact Or.inr (by rwa [next_exact h hh ha hd hs hp])
  exact Or.inl ⟨next_absent h hh ha hd hs hi,hi⟩

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.next_exact
#print axioms Manuscript.Details.FindMark.next_absent
#print axioms Manuscript.Details.FindMark.next_cases

