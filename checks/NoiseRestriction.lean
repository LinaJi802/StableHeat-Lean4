import checks.NoiseEvent

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped BoundedContinuousFunction Classical
variable {Ω Δ E D : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D]
  {P : Measure Ω} {Q : Measure Δ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → D} {Y : E → Measure StableHeat.Mark} {C C' : Set (Measure StableHeat.Mark)}
  {τ : Measure (Measure StableHeat.Mark)} {s t : ℝ}

lemma Vague.restricted (h : Vague Y) (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : ∀ i, (ρs i : Measure E).map Y = τ) (hv : Continuous V)
    (hc : MeasurableSet C) (f : D →ᵇ ℝ) :
    Tendsto (fun i => ∫ z, f z ∂(((ρs i : Measure E).restrict (Y ⁻¹' C)).map V))
      atTop (𝓝 (∫ z, f z ∂(((ρ : Measure E).restrict (Y ⁻¹' C)).map V))) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (h.project hw hm hv (markEvent_meas hc)) (chooseTest f)
  simp_rw [ProbabilityMeasure.toMeasure_map,chooseTest_integral hv.measurable h.measurable hc] at ht
  simpa only [integral_map hv.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    using ht

theorem Vague.factor_limit (h : Vague Y) (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : ∀ i, (ρs i : Measure E).map Y = τ) (hv : Continuous V)
    (hc : MeasurableSet C) (hc' : MeasurableSet C') {q : ℝ≥0∞} (hq : q ≠ ∞)
    (he : ∀ i, ((ρs i : Measure E).restrict (Y ⁻¹' C')).map V =
      q • ((ρs i : Measure E).restrict (Y ⁻¹' C)).map V) :
    ((ρ : Measure E).restrict (Y ⁻¹' C')).map V =
      q • ((ρ : Measure E).restrict (Y ⁻¹' C)).map V := by
  have : IsFiniteMeasure (q • ((ρ : Measure E).restrict (Y ⁻¹' C)).map V) :=
    ⟨by rw [smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top hq.lt_top (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have h₁ := h.restricted hw hm hv hc' f
  simp_rw [he,integral_smul_measure] at h₁
  rw [integral_smul_measure]
  exact tendsto_nhds_unique h₁ ((h.restricted hw hm hv hc f).const_smul _)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Vague.restricted
#print axioms Manuscript.Mesh.Vague.factor_limit

