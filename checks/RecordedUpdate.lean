import checks.ShiftEveryBin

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
def afterPoint (a d s : ℝ) (ν : State) (p : Mark) :=
  trimState (first a d ν (p.1-s) + ask a d s ν p • Measure.dirac p.2.1)

lemma response_active {A : Set ℝ} (hp : N ω {p} = 1) (h : response a d μ t ω p A ≠ 0) (F) :
    Selected (N ω) (actual a d F μ ω) p ∧ p.1 ≤ t := by
  by_cases hi : p.1 ∈ Ioc 0 t
  · have hb : bill a d μ ω p ≠ 0 := by
      intro he
      simp [response,hi,he] at h
    exact ⟨⟨Or.inr (pos_iff_ne_zero.mpr hb),hi.1,hp⟩,hi.2⟩
  · simp [response,hi] at h

lemma response_atom (hp : 0 < p.1) (a d μ ω) :
    response a d μ p.1 ω p = bill a d μ ω p • Measure.dirac p.2.1 := by
  simp [response,hp,survival,diffuse]
  rfl

lemma response_at_first (h : Good a d μ ω)
    (hp : Earliest (N ω) (actual a d F μ ω ∩ later s) p) (A : Set ℝ) :
    (∫⁻ q in later s, response a d μ p.1 ω q A ∂N ω) = response a d μ p.1 ω p A := by
  have hi := hp.1.2.2
  have hl := (h.atPoint (show N ω {p} ≠ 0 from hi.symm ▸ one_ne_zero)).2.1.2
  have he : (fun q => response a d μ p.1 ω q A) =ᵐ[(N ω).restrict (later s)]
      ({p} : Set Mark).indicator (fun _ => response a d μ p.1 ω p A) := by
    filter_upwards [ae_restrict_of_ae h.marks,ae_restrict_mem (later_meas s)] with q hq hs
    by_cases hh : q = p
    · simp [hh]
    rw [indicator_of_notMem (show q ∉ ({p} : Set Mark) from hh)]
    by_contra hn
    obtain ⟨hr,ht⟩ := response_active hq.2.1.1 hn F
    have hu := hp.2 q ⟨⟨hr.1,hs⟩,hr.2⟩
    exact hh (Selection.distinct_time hi hr.2.2 hl (hu.antisymm ht)).symm
  rw [lintegral_congr_ae he,lintegral_indicator_const (measurableSet_singleton _),
    Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr hp.1.1.2),hi,mul_one]

lemma update_exact (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : Earliest (N ω) (actual a d F μ ω ∩ later s) p) :
    afterPoint a d s (state a d μ s ω) p = state a d μ p.1 ω := by
  have ht := (later_iff _ _).mp hp.1.1.2
  apply congrArg trimState
  ext A hA
  rw [raw_split h ha hd hs ht hA,response_at_first h hp,response_atom hp.1.2.1,
    hp.clear.ask_eq h ha hd hs ht,add_apply]

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.response_active
#print axioms Manuscript.Details.FindMark.response_atom
#print axioms Manuscript.Details.FindMark.response_at_first
#print axioms Manuscript.Details.FindMark.update_exact

