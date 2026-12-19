import checks.GapOptional

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable {D : ℝ → Ω → ℝ}


lemma Bounded.measurable (G : Bounded ℱ τ) :
    Measurable[G.stop.measurableSpace] τ := by
  exact G.stop.measurable.untopA

namespace Endpoint
variable (J : Endpoint P ℱ D)
include J

lemma trim (G : Bounded ℱ τ) (hc : 0 < b)
    (hn : ∀ᵐ w ∂P, 0 ≤ D 1 w ∧ 0 ≤ D (τ w) w) :
    (P.withDensity fun w => ENNReal.ofReal (D 1 w / b)).trim G.stop.measurableSpace_le =
      (P.withDensity fun w => ENNReal.ofReal (D (τ w) w / b)).trim G.stop.measurableSpace_le := by
  have hl := G.stop.measurableSpace_le
  refine @Measure.ext _ G.stop.measurableSpace _ _ fun A hA => ?_
  rw [trim_measurableSet_eq hl hA,trim_measurableSet_eq hl hA,
    withDensity_apply _ (hl _ hA),withDensity_apply _ (hl _ hA),
    ← ofReal_integral_eq_lintegral_ofReal (J.int.div_const _).integrableOn
      (ae_restrict_of_ae (hn.mono fun _ h => div_nonneg h.1 hc.le)),
    ← ofReal_integral_eq_lintegral_ofReal ((J.stopped_int G).div_const _).integrableOn
      (ae_restrict_of_ae (hn.mono fun _ h => div_nonneg h.2 hc.le)),
    integral_div,integral_div,J.mean_event G hA]

lemma transfer (G : Bounded ℱ τ) (hc : 0 < b)
    (hn : ∀ᵐ w ∂P, 0 ≤ D 1 w ∧ 0 ≤ D (τ w) w)
    {Y : Ω → ℝ≥0∞} (hy : Measurable[G.stop.measurableSpace] Y) :
    (∫⁻ w, Y w ∂P.withDensity fun w => ENNReal.ofReal (D 1 w / b)) =
      ∫⁻ w, ENNReal.ofReal (D (τ w) w / b) * Y w ∂P := by
  have hm := (hy.mono G.stop.measurableSpace_le le_rfl).aemeasurable (μ := P)
  rw [← lintegral_trim G.stop.measurableSpace_le hy,J.trim G hc hn,
    lintegral_trim G.stop.measurableSpace_le hy,
    lintegral_withDensity_eq_lintegral_mul₀
      (((J.stopped_int G).div_const b).aemeasurable.ennreal_ofReal) hm]
  rfl

end Endpoint

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.Bounded.measurable
#print axioms StableHeat.Growth.SourceStop.Endpoint.trim
#print axioms StableHeat.Growth.SourceStop.Endpoint.transfer

