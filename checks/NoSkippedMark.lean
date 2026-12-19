import checks.CursorLaw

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

lemma listed (he : clock a d F μ ω n < (entry a d F μ ω n).1) :
    Selected (N ω) (actual a d F μ ω) (entry a d F μ ω n) :=
  ⟨(H.before he).1.1.1,(H.before he).1.2⟩

lemma listed_pos (hp : Selected (N ω) (actual a d F μ ω) (entry a d F μ ω n)) :
    clock a d F μ ω n < (entry a d F μ ω n).1 := by
  by_contra! he
  exact hp.2.1.ne (congrArg Prod.fst (H.after he).1).symm

omit H in
lemma ordered (hij : i < j) (hj : clock a d F μ ω j < (entry a d F μ ω j).1) :
    (entry a d F μ ω i).1 < (entry a d F μ ω j).1 := by
  rcases lt_or_ge (clock a d F μ ω i) (entry a d F μ ω i).1 with hi|hi
  · exact lt_of_eq_of_lt (congrArg Prod.fst (cursor_next hi)).symm
      (((clock_mono _ _ _ _ _) (Nat.succ_le_of_lt hij)).trans_lt hj)
  · exact (hi.trans ((clock_mono _ _ _ _ _) hij.le)).trans_lt hj

lemma terminates (t : ℝ) :
    ∃ n, (entry a d F μ ω n).1 ≤ clock a d F μ ω n ∨ t ≤ (entry a d F μ ω n).1 := by
  by_contra! hi
  have hs : StrictMono (fun n => (entry a d F μ ω n).1) :=
    fun _ j hij => ordered hij (hi j).1
  have he : (range (entry a d F μ ω)).Finite := by
    apply (H.seen.locally_finite t).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨H.listed (hi n).1,(hi n).2.le⟩
  exact infinite_range_of_injective (f := entry a d F μ ω)
    (fun _ _ h => hs.injective (congrArg Prod.fst h)) he

lemma no_skip (hp : Selected (N ω) (actual a d F μ ω) p)
    (hs : clock a d F μ ω n < p.1) :
    clock a d F μ ω n < (entry a d F μ ω n).1 ∧ (entry a d F μ ω n).1 ≤ p.1 := by
  have hh : Selected (N ω) (actual a d F μ ω ∩ later (clock a d F μ ω n)) p :=
    ⟨⟨hp.1,(later_iff _ _).mpr hs⟩,hp.2⟩
  have hy := (H.alternatives n).resolve_left fun h => h.2 ⟨p,hh⟩
  exact ⟨(later_iff _ _).mp hy.1.1.2,hy.2 p hh⟩

end Run

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Run.listed
#print axioms Manuscript.Details.FindMark.Run.listed_pos
#print axioms Manuscript.Details.FindMark.Run.ordered
#print axioms Manuscript.Details.FindMark.Run.terminates
#print axioms Manuscript.Details.FindMark.Run.no_skip

