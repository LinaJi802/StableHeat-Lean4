import checks.RecordedActivity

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
def Clear (m : Measure Mark) (D : Set Mark) (s t : ℝ) : Prop :=
  ∀ p, Selected m D p → p.1 < t → p.1 ≤ s

lemma Clear.mono (h : Clear m D s t) (hu : u ≤ t) : Clear m D s u :=
  fun p hp ht => h p hp (ht.trans_le hu)

lemma Earliest.clear (h : Earliest m (D ∩ later s) p) : Clear m D s p.1 := by
  intro q hq ht
  exact le_of_not_gt fun hs =>
    ht.not_ge (h.2 q ⟨⟨hq.1,(later_iff _ _).mpr hs⟩,hq.2⟩)

lemma Clear.before (hc : Clear (N ω) (actual a d F μ ω) s t) (h : Good a d μ ω) :
    ∀ p ∈ h.points t, p.1 < t → p.1 ≤ s := by
  intro p hp
  have hy := h.mem.mp hp
  exact hc p ⟨Or.inr hy.1.2,hy.1.1.1,hy.2⟩

lemma seed_value (a d ν x) (ht : 0 < t) :
    seed a d ν t x = ENNReal.ofReal (fade a d t * M t x ν) := by
  rw [seed,ite_eq_left ht,ENNReal.ofReal_mul (fade_pos _ _ _).le]
  rfl

lemma Clear.flow_eq (hc : Clear (N ω) (actual a d F μ ω) s t) (h : Good a d μ ω)
    (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : s < t) (x) :
    seed a d (state a d μ s ω) (t-s) x = limit a d μ ω t x := by
  rw [seed_value _ _ _ _ (sub_pos.mpr ht),← h.density_flow ha hd hs ht (hc.before h),
    density,ENNReal.ofReal_toReal (h.finite_limit ha hd _ _)]

lemma Clear.ask_eq (hc : Clear (N ω) (actual a d F μ ω) s p.1) (h : Good a d μ ω)
    (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : s < p.1) :
    ask a d s (state a d μ s ω) p = bill a d μ ω p := by
  rw [ask,hc.flow_eq h ha hd hs ht]
  rfl

lemma first_proposed (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hp : Earliest (N ω) (actual a d F μ ω ∩ later s) p) :
    Earliest (N ω) (propose a d F s (state a d μ s ω)) p := by
  have hs' := (later_iff _ _).mp hp.1.1.2
  refine ⟨⟨⟨hs',?_⟩,hp.1.2⟩,fun q hq => hp.2 q ⟨propose_subset h ha hd hs F hq.1,hq.2⟩⟩
  rw [hp.clear.ask_eq h ha hd hs hs']
  exact hp.1.1.1

end FindMark

end Details

end Manuscript

#print axioms Manuscript.Details.FindMark.Clear.mono
#print axioms Manuscript.Details.FindMark.Earliest.clear
#print axioms Manuscript.Details.FindMark.Clear.before
#print axioms Manuscript.Details.FindMark.seed_value
#print axioms Manuscript.Details.FindMark.Clear.flow_eq
#print axioms Manuscript.Details.FindMark.Clear.ask_eq
#print axioms Manuscript.Details.FindMark.first_proposed

