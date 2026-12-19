import checks.StoppedBins
import StableHeat.Restart.State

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

lemma coe_time_le {x : WithTop ℝ} (h : x ≤ t) :
    x = ↑(x.untopD 0) ∧ x.untopD 0 ≤ t := by
  cases x with
  | top => exact ((WithTop.coe_lt_top t).not_ge h).elim
  | coe x => exact ⟨rfl,WithTop.coe_le_coe.mp h⟩

lemma stopped_locked (hτ : IsStoppingTime (flow a) τ) (hw : τ ω ≤ t) (hp : t < p.1) :
    τ (mark a ω p) = τ ω := by
  have ha := coe_time_le hw
  have hb : τ (mark a ω p) ≤ t := ((hτ t).2 ω p hp).mpr hw
  have hc := coe_time_le hb
  apply le_antisymm
  · conv_rhs => rw [ha.1]
    exact ((hτ _).2 ω p (ha.2.trans_lt hp)).mpr ha.1.le
  · conv_rhs => rw [hc.1]
    exact ((hτ _).2 ω p (hc.2.trans_lt hp)).mp hc.1.le

def resumeState (a d : ℝ) (μ : State) (τ : World → WithTop ℝ) (w : World) :=
  Cut.state a d μ ((τ w).untopD 0) w

lemma resumeState_at (hτ : IsStoppingTime (flow a) τ) {D : Set State} (hD : MeasurableSet D)
    (d μ t) : MeasurableSet[flow a t] (resumeState a d μ τ ⁻¹' D ∩ {w | τ w ≤ t}) := by
  have hm : Measurable (resumeState a d μ τ) :=
    Cut.mstate _ _ _ (hτ.measurable'.untopD 0) measurable_id'
  refine ⟨(hm hD).inter (hτ t).1,fun ω p hp => ?_⟩
  have hh : τ (mark a ω p) ≤ t ↔ τ ω ≤ t := (hτ t).2 ω p hp
  simp only [mem_inter_iff,mem_ofPred_eq,mem_preimage,hh]
  refine and_congr_left fun hw => ?_
  rw [resumeState,resumeState,stopped_locked hτ hw hp,Cut.state_before _ _ _ _ ω p
    ((coe_time_le hw).2.trans_lt hp)]

end Details

end Manuscript

#print axioms Manuscript.Details.coe_time_le
#print axioms Manuscript.Details.stopped_locked
#print axioms Manuscript.Details.resumeState_at

