import checks.StateAtStop
import StableHeat.HalfLine.Filtration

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


def capAt (τ : World → WithTop ℝ) (t : ℝ) (w : World) :=
  min (τ w) (t : WithTop ℝ)

lemma capAt_stop (hτ : IsStoppingTime (flow a) τ) (t) :
    IsStoppingTime (flow a) (capAt τ t) := hτ.min (isStoppingTime_const _ _)

lemma capAt_le (τ t w) : capAt τ t w ≤ t := min_le_right _ _

lemma capAt_nn (h₀ : ∀ w, ↑(0:ℝ) ≤ τ w) (ht : 0 ≤ t) (w) : ↑(0:ℝ) ≤ capAt τ t w :=
  le_min (h₀ w) (WithTop.coe_le_coe.mpr ht)

def held (a d : ℝ) (μ : State) (τ : World → WithTop ℝ) (t : ℝ) (w : World) :=
  mass (resumeState a d μ (capAt τ t) w)

lemma held_adapted (hτ : IsStoppingTime (flow a) τ) (d μ t) :
    Measurable[flow a t] (held a d μ τ t) :=
  mass_meas.comp ((resumeState_meas (capAt_stop hτ t) d μ).mono
    ((capAt_stop hτ t).measurableSpace_le_of_le_const (capAt_le τ t)) le_rfl)

lemma held_before (hs : ↑s ≤ τ ω) (a d μ) : held a d μ τ s ω = mass (state a d μ s ω) := by
  rw [held,resumeState,capAt,min_eq_right hs,WithTop.untopD_coe]

lemma held_after (hs : τ ω ≤ s) (hst : s ≤ t) (a d μ) :
    held a d μ τ s ω = held a d μ τ t ω := by
  rw [held,held,resumeState,resumeState,capAt,capAt,min_eq_left hs,
    min_eq_left (hs.trans (WithTop.coe_le_coe.mpr hst))]

lemma later_at_cap (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[flow a s] A)
    (hst : s ≤ t) :
    MeasurableSet[(capAt_stop hτ t).measurableSpace] (A ∩ {w | ↑s < τ w}) := by
  let D := A ∩ {w | ↑s < τ w}
  have hm : MeasurableSet[flow a s] D := hA.inter (hτ.measurableSet_gt s)
  refine ⟨le_iSup (flow a) s _ hm,fun r => ?_⟩
  rcases le_or_gt s r with hi|hi
  · exact ((flow a).mono hi _ hm).inter (capAt_stop hτ t r)
  have he : D ∩ {w | capAt τ t w ≤ r} = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro w ⟨hw,h⟩
    exact (lt_min ((WithTop.coe_lt_coe.mpr hi).trans hw.2)
      (WithTop.coe_lt_coe.mpr (hi.trans_le hst))).not_ge h
  rw [show A ∩ {w | ↑s < τ w} = D from rfl,he]
  exact @MeasurableSet.empty _ (flow a r)

end Details

end Manuscript

#print axioms Manuscript.Details.capAt_stop
#print axioms Manuscript.Details.capAt_le
#print axioms Manuscript.Details.capAt_nn
#print axioms Manuscript.Details.held_adapted
#print axioms Manuscript.Details.held_before
#print axioms Manuscript.Details.held_after
#print axioms Manuscript.Details.later_at_cap

