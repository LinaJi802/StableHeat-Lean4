import checks.ChargeConditional
import checks.StoppedFatou
import checks.StoppedLeftMass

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


lemma level_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n k) (T : ℝ≥0) :
    Budget (base a) (stoppedProcess (fun s : ℝ≥0 => held a d μ (liveStop a d μ n) s)
      (nnStop (massLevel a d μ k)) T) (mass μ) := by
  have hg := level_by_compensation ha hd μ k (liveStop_stopping a d μ n) (liveStop_nn a d μ n)
  refine ⟨ae_of_all _ (fun _ => mass_nn _), hg.integrable T, ?_⟩
  have he := hg.setIntegral_eq (show (0:ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at he
  rw [← he]
  have hz : stoppedProcess (fun s : ℝ≥0 => held a d μ (liveStop a d μ n) s)
      (nnStop (massLevel a d μ k)) 0 = fun _ => mass μ := by
    funext w
    rw [stoppedProcess_eq_of_le (show (↑(0:ℝ≥0) : WithTop ℝ≥0) ≤
      nnStop (massLevel a d μ k) w from bot_le)]
    simp only [NNReal.coe_zero, held_before (liveStop_nn a d μ n w),state_zero]
  rw [hz]
  simp

theorem preMass_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) (T : ℝ≥0) :
    Budget (base a) (fun w => stoppedPreMass a d μ n w T) (mass μ) := by
  refine Growth.Sampling.fatou_cap (fun k => level_budget ha hd μ n k T)
    ((stoppedPreMass_meas a d μ n).comp (measurable_id'.prodMk measurable_const)).aemeasurable
    (ae_of_all _ fun w => stoppedPreMass_nn a d μ n w T) ?_
  filter_upwards [levels_disappear ha hd μ (liveStop a d μ n),wipe_ae a T] with w hw hu
  filter_upwards [hw T] with k hk
  rw [hk T le_rfl, stoppedPreMass, hu]
  split
  · next h => exact (held_before h a d μ).symm.le
  · exact mass_nn _

end Details

end Manuscript

#print axioms Manuscript.Details.level_budget
#print axioms Manuscript.Details.preMass_budget

