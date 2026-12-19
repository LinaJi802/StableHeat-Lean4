import checks.CompensatedCount
import checks.LeftAtEveryTime
import StableHeat.Tight.Mass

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

def stoppedPreMass (a d : ℝ) (μ : SPDE.State) (n : ℕ) (ω : World) (s : ℝ) :=
  if s ≤ liveStop a d μ n ω then mass (state a d μ s (wipe s ω)) else 0

lemma stoppedPreMass_meas (a d μ n) : Measurable (uncurry (stoppedPreMass a d μ n)) :=
  Measurable.ite (liveStop_known a d μ n) (Cut.mass_meas.comp (mstate a d μ measurable_snd
    (mwipe measurable_snd measurable_fst))) measurable_const

lemma stoppedPreMass_nn (a d μ n ω s) : 0 ≤ stoppedPreMass a d μ n ω s := by
  unfold stoppedPreMass
  split
  · exact mass_nn _
  · exact le_rfl

lemma stoppedPreMass_left (ha : 0 < a) (hd : 0 < d) (h : Good a d μ ω)
    (hs : 0 < s) (n : ℕ) :
    stoppedPreMass a d μ n ω s = (Iic (liveStop a d μ n ω)).indicator
      (fun _ => mass (leftLim (fun t => state a d μ (max t 0) ω) s)) s := by
  simp only [stoppedPreMass,h.wipe_left ha hd.le hs,indicator_apply,mem_Iic]

lemma full_total (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State) (hs : 0 < s) :
    ∀ᵐ ω ∂base a, (∫⁻ y, Cut.limit a d μ ω s y) = ENNReal.ofReal (mass (state a d μ s ω)) := by
  filter_upwards [Cut.represents_at ha hd μ hs,Cut.good ha hd μ] with ω he h
  have hm : ENNReal.ofReal (mass (state a d μ s ω)) =
      (state a d μ s ω : Measure ℝ) univ := by simp [mass,← FiniteMeasure.ennreal_mass]
  rw [hm,he,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact lintegral_congr fun y =>
    (ENNReal.ofReal_toReal (h.finite_limit (zero_lt_one.trans ha.1) hd.le s y)).symm

end Details

end Manuscript

#print axioms Manuscript.Details.stoppedPreMass_meas
#print axioms Manuscript.Details.stoppedPreMass_nn
#print axioms Manuscript.Details.stoppedPreMass_left
#print axioms Manuscript.Details.full_total

