import checks.StoppedClock

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Levy Cut Cloud
variable {a d v u x y z r t b s T R C : ℝ} {μ η : SPDE.State} {n k : ℕ}
  {ω : World} {p : Mark}

def expectedStopped (a d T : ℝ) (μ : SPDE.State) (n : ℕ) :=
  ∫ ω, ∫ s in Ioc (0:ℝ) T,
    (if s ≤ liveStop a d μ n ω then
      mass (leftLim (fun t => state a d μ (max t 0) ω) s) else 0) ∂volume ∂base a

lemma expectedStopped_eq (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ T n) :
    expectedStopped a d T μ n =
      ∫ ω, ∫ s in Ioc (0:ℝ) T, stoppedPreMass a d μ n ω s ∂volume ∂base a := by
  apply integral_congr_ae
  filter_upwards [Cut.good ha hd μ] with ω h
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [stoppedPreMass,h.wipe_left (zero_lt_one.trans ha.1) hd.le hs.1]

lemma exposed_budget (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) (hT : 0 ≤ T) :
    Budget ((base a).prod (volume.restrict (Ioc 0 T))) (uncurry (stoppedPreMass a d μ n))
      (mass μ * T) := by
  have hm := stoppedPreMass_meas a d μ n
  refine Budget.of_cap hm (ae_of_all _ fun _ => stoppedPreMass_nn _ _ _ _ _ _)
    (mul_nonneg (mass_nn _) hT) ?_
  rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable,ENNReal.ofReal_mul (mass_nn μ)]
  exact exposed_cap ha hd μ T n

theorem exposed_real (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ n) (hT : 0 ≤ T) :
    (exposed a d T μ n).toReal = expectedStopped a d T μ n ∧
      expectedStopped a d T μ n ≤ mass μ * T := by
  have hi := exposed_budget ha hd μ n hT
  have he := integral_eq_lintegral_of_nonneg_ae hi.nn hi.int.aestronglyMeasurable
  rw [lintegral_prod _ (stoppedPreMass_meas a d μ n).ennreal_ofReal.aemeasurable] at he
  have h := hi.le
  rw [integral_prod _ hi.int] at he h
  rw [expectedStopped_eq ha hd]
  exact ⟨he.symm,h⟩

end Details

end Manuscript

#print axioms Manuscript.Details.expectedStopped_eq
#print axioms Manuscript.Details.exposed_budget
#print axioms Manuscript.Details.exposed_real

