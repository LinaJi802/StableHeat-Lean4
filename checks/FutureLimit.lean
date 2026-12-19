import checks.SplitTransfer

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

theorem Vague.marginal (h : Vague Y) (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : ∀ i, (ρs i : Measure E).map Y = τ) :
    (ρ : Measure E).map Y = τ := by
  have : IsFiniteMeasure τ := by rw [← hm 0]; infer_instance
  ext C hc
  have ht := h.restricted hw hm (V := fun _ => (0:ℝ)) continuous_const hc (1 : ℝ →ᵇ ℝ)
  have hu (L : Measure E) :
      (∫ z, (1 : ℝ →ᵇ ℝ) z ∂((L.restrict (Y ⁻¹' C)).map (fun _ => (0:ℝ)))) =
      (L.map Y C).toReal := by
    rw [Measure.map_apply h.measurable hc, integral_map measurable_const.aemeasurable
      (BoundedContinuousFunction.continuous _).measurable.aestronglyMeasurable]
    simp [Measure.real]
  simp_rw [hu,hm] at ht
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (tendsto_nhds_unique ht tendsto_const_nhds)

theorem Vague.split_limit (h : Vague Y) (hw : Tendsto ρs atTop (𝓝 ρ))
    (hm : ∀ i, (ρs i : Measure E).map Y = τ) (hv : Continuous V)
    (he : ∀ i, splitAtTime s (ρs i : Measure E) V Y) :
    splitAtTime s (ρ : Measure E) V Y := by
  refine (split_iff hv.measurable h.measurable s).mpr fun C G hc hg => ?_
  have hc' := early_borel s hc
  have hg' := later_meas s hg
  apply h.factor_limit hw hm hv hc' (hc'.inter hg') (measure_ne_top _ _)
  intro i
  have ht := (split_iff hv.measurable h.measurable s).mp (he i) C G hc hg
  rw [← Measure.map_apply h.measurable hg',hm] at ht
  rw [← Measure.map_apply h.measurable hg',h.marginal hw hm]
  exact ht

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Vague.marginal
#print axioms Manuscript.Mesh.Vague.split_limit

