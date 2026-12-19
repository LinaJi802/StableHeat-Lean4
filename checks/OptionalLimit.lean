import checks.ApproximateStop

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

namespace Endpoint
variable (J : Endpoint P ℱ D)
include J

lemma uniform (G : Bounded ℱ τ) :
    UniformIntegrable (fun n => P[D 1 | (G.rounded n).stop.measurableSpace]) 1 P :=
  J.int.uniformIntegrable_condExp fun n => (G.rounded n).stop.measurableSpace_le

lemma stopped_int (G : Bounded ℱ τ) : Integrable (fun w => D (τ w) w) P :=
  memLp_one_iff_integrable.mp ((J.uniform G).memLp_of_ae_tendsto (J.projects G) one_ne_zero)

lemma mean_event (G : Bounded ℱ τ) (hA : MeasurableSet[G.stop.measurableSpace] A) :
    (∫ w in A, D (τ w) w ∂P) = ∫ w in A, D 1 w ∂P := by
  have hu := J.uniform G
  have hl := tendsto_Lp_finite_of_tendsto_ae (le_refl (1:ℝ≥0∞)) ENNReal.one_ne_top
    (fun i => (integrable_condExp (f := D 1) (μ := P)
      (m := (G.rounded i).stop.measurableSpace)).aestronglyMeasurable) (memLp_one_iff_integrable.mpr (J.stopped_int G))
    hu.unifIntegrable (J.projects G)
  have hv := tendsto_setIntegral_of_L1' (fun w => D (τ w) w)
    (Eventually.of_forall fun _ => integrable_condExp) hl A
  refine tendsto_nhds_unique hv (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  exact (setIntegral_condExp (G.rounded n).stop.measurableSpace_le J.int
    (G.stop.measurableSpace_mono (G.rounded n).stop
      (fun w => WithTop.coe_le_coe.mpr (tick_ge ..)) _ hA)).symm

end Endpoint

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.Endpoint.uniform
#print axioms StableHeat.Growth.SourceStop.Endpoint.stopped_int
#print axioms StableHeat.Growth.SourceStop.Endpoint.mean_event

