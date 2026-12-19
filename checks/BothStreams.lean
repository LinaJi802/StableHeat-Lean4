import checks.CutByScans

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

structure Together (a d : ℝ) (F : Set Mark) (μ η : State) (w : World) : Prop where
  left : Run a d F μ w
  right : Run a d F η w
  common : actual a d F μ w = actual a d F η w

/-- The union of both lists of effective points. The list is locally
    finite even when its intensity in the ambient measure is infinite. -/
def jointList (a d : ℝ) (μ η : State) (w : World) :=
  {p : Mark | 0 < bill a d μ w p ∨ 0 < bill a d η w p}

lemma joint_stream (h : Good a d μ ω) (k : Good a d η ω) :
    Stream (N ω) (jointList a d μ η ω) := by
  refine ⟨h.marks.mono (fun _ hp => hp.2.1),fun t => ?_⟩
  refine (measure_mono (t := live a d t μ ω ∪ live a d t η ω) ?_).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h.finite _,k.finite _⟩))
  rintro p ⟨(hp|hp),ht⟩
  · exact Or.inl ⟨ht,hp⟩
  exact Or.inr ⟨ht,hp⟩

lemma joined (h : Good a d μ ω) (k : Good a d η ω) (ha : 0 < a) (hd : 0 ≤ d) :
    Together a d (jointList a d μ η ω) μ η ω := by
  have hl : actual a d (jointList a d μ η ω) μ ω = jointList a d μ η ω :=
    Set.ext fun _ => ⟨fun H => H.elim id Or.inl,Or.inl⟩
  have hr : actual a d (jointList a d μ η ω) η ω = jointList a d μ η ω :=
    Set.ext fun _ => ⟨fun H => H.elim id Or.inr,Or.inl⟩
  refine ⟨⟨ha,hd,h,?_⟩,⟨ha,hd,k,?_⟩,hl.trans hr.symm⟩
  · rw [hl]; exact joint_stream h k
  rw [hr]; exact joint_stream h k

lemma Together.next (H : Together a d F μ η ω) (hs : 0 ≤ s) :
    nextPoint a d F s (state a d μ s ω) ω = nextPoint a d F s (state a d η s ω) ω := by
  rcases next_cases H.left.ok H.left.seen H.left.ha H.left.hd hs with hn|hp
  · rw [H.common] at hn
    exact hn.1.trans (next_absent H.right.ok H.right.seen H.right.ha H.right.hd hs hn.2).symm
  rw [H.common] at hp
  exact (next_exact H.right.ok H.right.seen H.right.ha H.right.hd hs hp).symm

lemma Together.entries (H : Together a d F μ η ω)
    (hs : clock a d F μ ω n = clock a d F η ω n) :
    entry a d F μ ω n = entry a d F η ω n := by
  change nextPoint _ _ _ (clock a d F μ ω n) _ _ =
    nextPoint _ _ _ (clock a d F η ω n) _ _
  rw [H.left.agrees,H.right.agrees,H.next (clock_nonneg _ _ _ _ _ _),hs]

lemma Together.clocks (H : Together a d F μ η ω) (n) :
    clock a d F μ ω n = clock a d F η ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := H.entries ih
    rcases lt_or_ge (clock a d F μ ω n) (entry a d F μ ω n).1 with he|he
    · have he' := he
      rw [ih,hi] at he'
      exact (congrArg Prod.fst (cursor_next he)).trans ((congrArg Prod.fst hi).trans
        (congrArg Prod.fst (cursor_next he')).symm)
    have he' := he
    rw [ih,hi] at he'
    exact (congrArg Prod.fst (cursor_done he)).trans
      (ih.trans (congrArg Prod.fst (cursor_done he')).symm)

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.joint_stream
#print axioms Manuscript.Details.FindMark.joined
#print axioms Manuscript.Details.FindMark.Together.next
#print axioms Manuscript.Details.FindMark.Together.entries
#print axioms Manuscript.Details.FindMark.Together.clocks

