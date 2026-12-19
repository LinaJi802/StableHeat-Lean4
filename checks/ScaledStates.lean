import checks.SamplingParameters
import checks.BackwardClock
import checks.MeasureRatio

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


/-- In scaled coordinates the measure acts by the physical pushforward
with mass factor r^(-p), also when there is no pointwise density. -/
def barState (a r x : ℝ) (μ : State) :=
  ENNReal.ofReal (r^(-p a)) • (μ : Measure ℝ).map (coord r x)

lemma bar_eval (hr : 0 < r) (a x μ) (hf : Measurable f) :
    (∫ y, f y ∂barState a r x μ) = eval μ (zoom a r x f) := by
  have hc : Measurable (coord r x) := by unfold coord; fun_prop
  rw [barState,integral_smul_measure,ENNReal.toReal_ofReal (rpow_pos_of_pos hr _).le,
    integral_map hc.aemeasurable hf.aestronglyMeasurable,smul_eq_mul,
    ← integral_const_mul]
  rfl

lemma bar_gap (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x μ η) :
    (∫ y, StableHeat.F a y ∂barState a r x μ) - (∫ y, StableHeat.F a y ∂barState a r x η) =
      difference μ η (infiniteTest a r x) := by
  have hf := (spectral.1 a ha).smooth.continuous.measurable
  rw [bar_eval hr a x μ hf,bar_eval hr a x η hf]
  rfl

lemma old_profile (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x) (hg : Represents η g) :
    (∫ y, (StableHeat.F a y)^a ∂barState a r x η) =
      U a r (infiniteTest a r x) g := by
  have hf := (spectral.1 a ha).smooth.continuous.measurable
  rw [bar_eval hr a x η (hf.pow measurable_const),hg.eval,U,pair,pair,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change g y * (r^(-p a)*(StableHeat.F a (coord r x y))^a) =
    r * (g y * (zoom a r x (StableHeat.F a) y)^a)
  rw [power_zoom ha.1 hr ((spectral.1 a ha).positive _).le]
  field_simp

lemma bar_ratio (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x μ η) (hf : Measurable f) :
    ((∫ y, StableHeat.F a y*f y ∂barState a r x μ) -
      (∫ y, StableHeat.F a y*f y ∂barState a r x η)) /
      difference μ η (infiniteTest a r x) =
    difference μ η (zoom a r x (carrier a f)) / difference μ η (infiniteTest a r x) := by
  have hm : Measurable (fun y => StableHeat.F a y * f y) := (spectral.1 a ha).smooth.continuous.measurable.mul hf
  rw [bar_eval hr a x μ hm,bar_eval hr a x η hm]
  rfl

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.bar_eval
#print axioms StableHeat.Growth.Sampling.bar_gap
#print axioms StableHeat.Growth.Sampling.old_profile
#print axioms StableHeat.Growth.Sampling.bar_ratio

