import checks.RawPeak
import checks.FatouTail

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint Cloud
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} [IsProbabilityMeasure P]


theorem swing_mean (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (μ : SPDE.State) (hT : 0 ≤ T) :
    Budget P (peak (swings (R.path d μ) μ) T) ((1+4^a/(a-1))*(mass μ*T)^(1/a)) := by
  apply tail_mean ha.1 (by positivity) (mul_nonneg (mass_nn _) hT) _
    (peak_nonneg _ _) (fun _ hv => peak_by_fatou R ha hd μ hT hv)
  exact ((regular_mass_integral (R.regular ha hd μ) T).peak_measurable hT).mono (ℱ.le T) le_rfl

lemma raw_swing_cadlag (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State) :
    ∀ᵐ w ∂base a, IsCadlag (fun t => swings (Cut.state a d μ) μ (max t 0) w) :=
  (regularized ha hd μ).cadlag.mono fun _ h =>
    (h.continuous_comp mass_cont).sub (IsCadlag.const (c := mass μ))

lemma swing_back (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (hT : 0 ≤ T) :
    Integrable (peak (swings (Cut.state a d μ) μ) T) (base a) := by
  have hm := raw_peak_meas (I := swings (Cut.state a d μ) μ)
    (raw_swing_cadlag ha hd μ) hT (fun t _ =>
      (Cut.mass_meas.comp (Cut.mstate a d μ measurable_const measurable_id')).sub measurable_const)
  have he : peak (swings (Cut.state a d μ) μ) T ∘ R.config =
      peak (swings (R.path d μ) μ) T := rfl
  rw [← R.config_law.integrable_comp hm.aestronglyMeasurable,he]
  exact (swing_mean R ha hd μ hT).int

lemma raw_peak_integrable (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ : SPDE.State)
    (hT : 0 ≤ T) :
    Integrable (peak (swings (Cut.state a d μ) μ) T) (base a) :=
  swing_back (toRain (Cloud.noise a)) ha hd μ hT

end Details

end Manuscript

#print axioms Manuscript.Details.swing_mean
#print axioms Manuscript.Details.raw_swing_cadlag
#print axioms Manuscript.Details.swing_back
#print axioms Manuscript.Details.raw_peak_integrable

