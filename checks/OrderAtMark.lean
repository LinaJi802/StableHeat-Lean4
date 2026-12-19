import checks.BothStreams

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

lemma first_order (a d t) (ho : (μ : Measure ℝ) ≤ η) :
    first a d μ t ≤ first a d η t := by
  refine Measure.le_iff.mpr fun A _ => ?_
  simp only [Cut.first,smul_apply,smul_eq_mul]
  exact mul_le_mul_right (diffuse_mono ho t A) _

lemma trim_first (a d μ t) :
    (trimState (first a d μ t) : Measure ℝ) = first a d μ t := by
  refine trimState_eq _ ?_
  rw [Cut.first,smul_apply,smul_eq_mul,diffuse_total]
  unfold survival
  finiteness

lemma Together.bills (H : Together a d F μ η ω) (hs : 0 ≤ s)
    (ho : (state a d μ s ω : Measure ℝ) ≤ state a d η s ω)
    (hp : Earliest (N ω) (actual a d F μ ω ∩ later s) p) :
    bill a d μ ω p ≤ bill a d η ω p := by
  have hp' := hp
  rw [H.common] at hp'
  have ht := (later_iff _ _).mp hp.1.1.2
  rw [← hp.clear.ask_eq H.left.ok H.left.ha H.left.hd hs ht,
    ← hp'.clear.ask_eq H.right.ok H.right.ha H.right.hd hs ht]
  exact jump_mono H.left.ha _ _ (seed_mono ho a d _ _)

lemma Together.jump (H : Together a d F μ η ω) (hs : 0 ≤ s)
    (ho : (state a d μ s ω : Measure ℝ) ≤ state a d η s ω)
    (hp : Earliest (N ω) (actual a d F μ ω ∩ later s) p) :
    (state a d μ p.1 ω : Measure ℝ) ≤ state a d η p.1 ω := by
  have hp' := hp
  rw [H.common] at hp'
  have ht := (later_iff _ _).mp hp.1.1.2
  have h := H.left.ok
  have k := H.right.ok
  have ha := H.left.ha
  have hd := H.left.hd
  rw [h.raw ha hd,k.raw ha hd]
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [raw_split h ha hd hs ht hA,raw_split k ha hd hs ht hA,response_at_first h hp,
    response_at_first k hp',response_atom hp.1.2.1,response_atom hp.1.2.1,
    smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact add_le_add (first_order _ _ _ ho A) (mul_le_mul_left (H.bills hs ho hp) _)

lemma Together.induct (H : Together a d F μ η ω) (ho : (μ : Measure ℝ) ≤ η) (n) :
    (state a d μ (clock a d F μ ω n) ω : Measure ℝ) ≤ state a d η (clock a d F μ ω n) ω := by
  induction n with
  | zero =>
    rw [show clock a d F μ ω 0 = 0 from rfl,state_zero,state_zero]
    exact ho
  | succ n ih =>
    rcases lt_or_ge (clock a d F μ ω n) (entry a d F μ ω n).1 with he|he
    · rw [show clock a d F μ ω (n+1) = (entry a d F μ ω n).1 from
        congrArg Prod.fst (cursor_next he)]
      exact H.jump (clock_nonneg _ _ _ _ _ _) ih (H.left.before he)
    rw [show clock a d F μ ω (n+1) = clock a d F μ ω n from congrArg Prod.fst (cursor_done he)]
    exact ih

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.first_order
#print axioms Manuscript.Details.FindMark.trim_first
#print axioms Manuscript.Details.FindMark.Together.bills
#print axioms Manuscript.Details.FindMark.Together.jump
#print axioms Manuscript.Details.FindMark.Together.induct

