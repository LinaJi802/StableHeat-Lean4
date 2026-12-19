import checks.LocalizeAtMass
import checks.RegularMassIntegral
import StableHeat.Atoms.Sides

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
variable {n k : ℕ}


variable {F : World → Mark → ℝ}

/-- Whether the charge is paid at time t only depends on marks strictly before t. -/
lemma through_unchanged (hτ : IsStoppingTime (flow a) τ) (ω p) (ht : t ≤ p.1) :
    ↑t ≤ τ (mark a ω p) ↔ ↑t ≤ τ ω := by
  rw [← not_lt,← not_lt (b := (t:WithTop ℝ))]
  apply not_congr
  constructor
  · intro h
    have he := (coe_time_le h.le).1
    have hl := WithTop.coe_lt_coe.mp (he.ge.trans_lt h)
    exact (((hτ _).2 ω p (hl.trans_le ht)).mp he.le).trans_lt (WithTop.coe_lt_coe.mpr hl)
  · intro h
    have he := (coe_time_le h.le).1
    have hl := WithTop.coe_lt_coe.mp (he.ge.trans_lt h)
    exact (((hτ _).2 ω p (hl.trans_le ht)).mpr he.le).trans_lt (WithTop.coe_lt_coe.mpr hl)

def through (τ : World → WithTop ℝ) (F : World → Mark → ℝ) (w : World) (p : Mark) :=
  if ↑p.1 ≤ τ w then F w p else 0

lemma through_aware (hτ : IsStoppingTime (flow a) τ) (h : Aware a F) :
    Aware a (through τ F) := by
  let E := {q : World × Mark | ↑q.2.1 ≤ τ q.1}
  have hm : MeasurableSet E :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_snd.fst)
      (hτ.measurable'.comp measurable_fst)
  have he : uncurry (through τ F) = E.indicator (uncurry F) := by
    funext q
    simp [E,indicator_apply,through,uncurry]
  refine ⟨by rw [he];exact h.meas.indicator hm,?_,by rw [he];exact h.int.indicator hm⟩
  intro w p q hp
  unfold through
  rw [if_congr (through_unchanged hτ w q hp) (h.early w p q hp) rfl]

def charge (a d : ℝ) (μ : State) (s t : ℝ) := reward a d μ s t (fun _ _ => 1)

lemma charge_aware (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hs : 0 ≤ s) (hst : s ≤ t) :
    Aware a (charge a d μ s t) :=
  reward_aware ha hd μ hs hst measurable_const (fun _ _ => le_refl |(1:ℝ)|)

end Details

end Manuscript

#print axioms Manuscript.Details.through_unchanged
#print axioms Manuscript.Details.through_aware
#print axioms Manuscript.Details.charge_aware

