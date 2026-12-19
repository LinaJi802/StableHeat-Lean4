import checks.StoppedRain
import StableHeat.Recode.Bins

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

def resumeNoise (a : ℝ) (τ : World → WithTop ℝ) (w : World) :=
  future a ((τ w).untopD 0) w

lemma resume_meas (hτ : IsStoppingTime (flow a) τ) : Measurable (resumeNoise a τ) :=
  (mbins a).comp (random_recent measurable_id' (hτ.measurable'.untopD 0))

lemma resume_law (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) :
    ((base a).restrict A).map (resumeNoise a τ) = base a A • base a := by
  change ((base a).restrict A).map (bins a ∘ (fun w => recent ((τ w).untopD 0) (N w))) = _
  rw [← Measure.map_map (mbins _) (random_recent measurable_id' (hτ.measurable'.untopD 0)),
    stopped_rain hτ hA ht,Measure.map_smul _ (mbins _).aemeasurable]
  exact congrArg (fun m => base a A • m) (Counting.bins_law a).map_eq

lemma resume_points (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) :
    ∀ᵐ w ∂(base a).restrict A, N (resumeNoise a τ w) = recent ((τ w).untopD 0) (N w) := by
  let S := fun w => recent ((τ w).untopD 0) (N w)
  have hm : Measurable S := random_recent measurable_id' (hτ.measurable'.untopD 0)
  have hq : QuasiMeasurePreserving S ((base a).restrict A) (Counting.shared a) := by
    refine ⟨hm.aemeasurable,?_⟩
    rw [show ((base a).restrict A).map S = _ from stopped_rain hτ hA ht]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hi : ∀ᵐ m ∂Counting.shared a, ∀ i, m (area (intensity a) i) < ∞ := by
    refine ae_all_iff.mpr fun i => ?_
    rw [Counting.shared,ae_map_iff Counting.cloud_meas.aemeasurable
      (measurableSet_lt (Measure.measurable_coe (marea _ _)) measurable_const)]
    exact finite_count (intensity a) (marea _ _) (by
      simpa only [part,Measure.restrict_apply_univ] using measure_lt_top (part (intensity a) i) univ)
  exact (hq.ae hi).mono fun _ hw => bins_N hw

lemma untop_nonneg {x : WithTop ℝ} (hx : ↑(0:ℝ) ≤ x) : 0 ≤ x.untopD 0 := by
  cases x with
  | top => exact le_rfl
  | coe x => exact WithTop.coe_le_coe.mp hx

end Details

end Manuscript

#print axioms Manuscript.Details.resume_meas
#print axioms Manuscript.Details.resume_law
#print axioms Manuscript.Details.resume_points
#print axioms Manuscript.Details.untop_nonneg

