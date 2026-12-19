import checks.PeakSplitBounds

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T v x y : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {F : Poisson.Field Ω} {H : SPDE.Density Ω}
variable [IsProbabilityMeasure P] {I J K : ℝ → Ω → ℝ}

theorem split_probability (hI : IntegralOn N₀ F T I) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) (hv : 0 < v) :
    P.real {w | v < peak I T w} ≤ 96*v^(-a)*(inputPower P a T H).toReal := by
  obtain ⟨⟨J,hJ⟩,⟨K,hK⟩⟩ := split_integrals N₀ ha hT hh hi hf hb v
  have h₁ := low_probability hJ ha hT hh hi hf hb hv
  have h₂ := high_probability hK ha hT hh hi hf hb hv
  have h₀ : P.real {w | v < peak I T w} ≤
      P.real ({w | v/2 < peak J T w} ∪ {w | v/2 < peak K T w}) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (split_event hI hJ hK hT))
  exact h₀.trans ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))

theorem split_mean (hI : IntegralOn N₀ F T I) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hh : Predictable ℱ H) (hi : inputPower P a T H < ∞)
    (hf : Known ℱ F) (hb : Controlled P a T F H) :
    Budget P (peak I T) ((1+96/(a-1))*(inputPower P a T H).toReal^(1/a)) :=
  tail_mean ha.1 (by positivity : (0:ℝ) ≤ 96) ENNReal.toReal_nonneg
    ((hI.peak_measurable hT).mono (ℱ.le T) le_rfl) (peak_nonneg I T)
    (fun _ => split_probability hI ha hT hh hi hf hb)

end Details

end Manuscript

#print axioms Manuscript.Details.split_probability
#print axioms Manuscript.Details.split_mean

