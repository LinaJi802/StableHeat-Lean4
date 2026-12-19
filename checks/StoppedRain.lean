import checks.TailEquality
import checks.DelayedRestart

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

/-- The complete future point measure at a stopping time has the starting law,
    independently of everything recorded by that time. The time may be infinite
    outside the event being tested. -/
theorem stopped_rain (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) :
    ((base a).restrict A).map (fun w => recent ((τ w).untopD 0) (N w)) =
      base a A • (base a).map N := by
  let S := fun w => recent ((τ w).untopD 0) (N w)
  have hs : Measurable S := random_recent measurable_id' (hτ.measurable'.untopD 0)
  have hn : Measurable (N : World → Measure Mark) :=
    Measure.measurable_of_measurable_coe _ fun _ hm => mN_eval hm
  have hi (r : ℝ) (hr : 0 < r) :
      (((base a).restrict A).map S).map (tailMeasure r) =
        (base a A • (base a).map N).map (tailMeasure r) := by
    let D (m : Measure Mark) := m.map (advance r)
    let V := fun w => recent ((τ w).untopD 0 + r) (N w)
    let U := fun w : World => recent r (N w)
    have hd : Measurable D := Measure.measurable_map _ (advance_meas _)
    have hv : Measurable V := random_recent measurable_id' ((hτ.measurable'.untopD 0).add measurable_const)
    have hu : Measurable U := random_recent measurable_id' measurable_const
    have hl : tailMeasure r ∘ S = D ∘ V := by
      funext w
      simp only [comp_apply,S,D,V,← advance_recent,reset_twice _ _ hr.le]
    have hj : tailMeasure r ∘ (N : World → Measure Mark) = D ∘ U :=
      funext fun _ => (advance_recent _ _).symm
    have hx : ((base a).restrict A).map V = base a A • (base a).map N :=
      delayed_restart hτ hA ht hr
    have hy : (base a).map U = (base a).map N := reset_law a hr.le
    rw [Measure.map_map (tailMeasure_meas _) hs,hl,← Measure.map_map hd hv,hx,
      Measure.map_smul _ hd.aemeasurable,Measure.map_smul _ (tailMeasure_meas _).aemeasurable,
      Measure.map_map (tailMeasure_meas _) hn,hj,← Measure.map_map hd hu,hy]
  have he := tail_equality hi
  have hz : tailMeasure 0 ∘ S = S := funext fun _ => recent_positive _ _
  rw [Measure.map_map (tailMeasure_meas _) hs,hz,
    Measure.map_smul _ (tailMeasure_meas _).aemeasurable,Measure.map_map (tailMeasure_meas _) hn] at he
  exact he.trans (congrArg (fun m => base a A • m) (base_positive a))

end Details

end Manuscript

#print axioms Manuscript.Details.stopped_rain

