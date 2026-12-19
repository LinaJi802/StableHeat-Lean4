import checks.HeldMartingale
import checks.SingleMassExit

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


open Growth.Sampling.Quadratic
/-- Rational times make this a stopping time for the original
    uncompleted filtration. On every good path it equals the first
    crossing defined using all nonnegative real times. -/
def massLevel (a d : ℝ) (μ : State) (k : ℕ) : World → WithTop ℝ :=
  massTime (state a d μ) (fun _ _ => 0) k

lemma massLevel_nn (a d μ k ω) : ↑(0:ℝ) ≤ massLevel a d μ k ω := by
  apply inf_lower
  rintro _ ⟨q,rfl,hq,_⟩
  exact WithTop.coe_le_coe.mpr hq

lemma massLevel_stopping (a d μ k) : IsStoppingTime (flow a) (massLevel a d μ k) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  unfold massLevel
  rw [exit_lt]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
  have hh : Measurable[flow a q] (jointMass (state a d μ) (fun _ _ => 0) q) :=
    (mass_meas.comp (Cut.adapted a d μ q)).add_const _
  exact measurableSet_lt measurable_const (hh.mono ((flow a).mono hq.2.le) le_rfl)

lemma massLevel_mono (a d μ ω) : Monotone fun k => massLevel a d μ k ω :=
  exit_mono _ _ _

lemma massLevel_limit (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) :
    (∀ k, massLevel a d μ k ω = firstAbove (state a d μ) k ω) ∧
      ∀ T : ℝ, ∀ᶠ k : ℕ in atTop, (↑T : WithTop ℝ) < massLevel a d μ k ω := by
  have hx : Cad (fun t => state a d μ t ω) := h.cadlag ha hd
  have hy : Cad (fun _ => (0:State)) := continuous_const.isCadlag
  refine ⟨fun k => ?_,fun T => ?_⟩
  · rw [firstAbove_eq]
    exact exit_exact (X := state a d μ) (Y := fun _ _ => 0) (w := ω) hx hy k
  exact exit_diverges (X := state a d μ) (Y := fun _ _ => 0) (w := ω) hx hy T

end Details

end Manuscript

#print axioms Manuscript.Details.massLevel_nn
#print axioms Manuscript.Details.massLevel_stopping
#print axioms Manuscript.Details.massLevel_mono
#print axioms Manuscript.Details.massLevel_limit

