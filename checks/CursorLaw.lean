import checks.RecordedSteps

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

structure Run (a d : ℝ) (F : Set Mark) (μ : State) (w : World) : Prop where
  ha : 0 < a
  hd : 0 ≤ d
  ok : Good a d μ w
  seen : Stream (N w) (actual a d F μ w)

lemma run_ae (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hf : MeasurableSet F) (hF : intensity a F < ∞) :
    ∀ᵐ w ∂base a, Run a d F μ w :=
  (actual_ae ha hd μ hf hF).mono fun _ h => ⟨zero_lt_one.trans ha.1,hd.le,h.1,h.2⟩

namespace Run
variable (H : Run a d F μ ω)
include H

lemma agrees (n) :
    (cursor a d F μ ω n).2 = state a d μ (clock a d F μ ω n) ω := by
  induction n with
  | zero => exact (state_zero ..).symm
  | succ n ih =>
    rcases lt_or_ge (clock a d F μ ω n) (entry a d F μ ω n).1 with he|he
    · have hs := clock_nonneg a d F μ ω n
      have hp : Earliest (N ω) (actual a d F μ ω ∩ later (clock a d F μ ω n))
          (entry a d F μ ω n) := by
        have hn := next_cases H.ok H.seen H.ha H.hd hs
        rw [← ih] at hn
        exact hn.resolve_left (fun h => he.not_ge ((congrArg Prod.fst h.1).trans_le hs))
      unfold clock
      rw [cursor_next he]
      exact (congrArg (fun x => afterPoint a d (clock a d F μ ω n) x (entry a d F μ ω n)) ih).trans
        (update_exact H.ok H.ha H.hd hs hp)
    · unfold clock
      rw [cursor_done he]
      exact ih

lemma alternatives (n) :
    (entry a d F μ ω n = (0,0,0) ∧ ¬∃ q, Selected (N ω)
      (actual a d F μ ω ∩ later (clock a d F μ ω n)) q) ∨
    Earliest (N ω) (actual a d F μ ω ∩ later (clock a d F μ ω n)) (entry a d F μ ω n) := by
  have hi := next_cases H.ok H.seen H.ha H.hd (clock_nonneg a d F μ ω n)
  rw [← H.agrees n] at hi
  exact hi

lemma before (he : clock a d F μ ω n < (entry a d F μ ω n).1) :
    Earliest (N ω) (actual a d F μ ω ∩ later (clock a d F μ ω n)) (entry a d F μ ω n) :=
  (H.alternatives n).resolve_left (fun h => he.not_ge
    ((congrArg Prod.fst h.1).trans_le (clock_nonneg _ _ _ _ _ _)))

lemma after (he : (entry a d F μ ω n).1 ≤ clock a d F μ ω n) :
    entry a d F μ ω n = (0,0,0) ∧ ¬∃ q, Selected (N ω)
      (actual a d F μ ω ∩ later (clock a d F μ ω n)) q :=
  (H.alternatives n).resolve_right fun h => ((later_iff _ _).mp h.1.1.2).not_ge he

end Run

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.run_ae
#print axioms Manuscript.Details.FindMark.Run.agrees
#print axioms Manuscript.Details.FindMark.Run.alternatives
#print axioms Manuscript.Details.FindMark.Run.before
#print axioms Manuscript.Details.FindMark.Run.after

