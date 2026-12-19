import checks.SmoothingDensity
import checks.HalfLineFromLimits

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

open Physical Bands
open scoped StableHeat.Joint
variable {T s : ℝ} {n : ℕ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {v : ℕ → ℝ × ℝ → ℝ}

open HalfLine
variable {Ω Ω' : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} {𝓖 : Filtration ℝ≥0 m} {𝓖' : Filtration ℝ≥0 m'}
  {a : ℝ} {μ : SPDE.State} {X : HalfLine.Process Ω} {u' : SpaceDensity Ω}
  {N : HalfLine.Rain a P 𝓖} {N' : HalfLine.Rain a P' 𝓖'}
  {Y : HalfLine.Process Ω'} {v' : SpaceDensity Ω'}

open scoped BoundedContinuousFunction
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma smoothed_observations (H : WeakEquation N μ X u') (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ) (F : Lone T →ᵇ ℝ) :
    Tendsto (fun n => ∫ p, F (heatedPath T n p) ∂P.map (fun w t => X t w))
      atTop (𝓝 (∫ f, F f ∂P.map (Statement.densityL1 u' T))) := by
  have h := (weakEquation_iff ha).mp H
  have hf := F.continuous.measurable
  have hm (n : ℕ) : Measurable (fun p => F (heatedPath T n p)) := hf.comp (heatedPath_meas T n)
  simp_rw [integral_map h.sample_meas.aemeasurable (hm _).aestronglyMeasurable,
    integral_map (Statement.densityL1_measurable H.1.predictable T).aemeasurable
      hf.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
    (fun n => ((hm n).comp h.sample_meas).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => F.norm_coe_le_norm _) ?_
  filter_upwards [heatedPath_limit H.1 T] with w hw
  exact (F.continuous.tendsto _).comp hw

/-- Identify the full L¹ law using the law of the measure-valued path
    and spatial heat smoothing converging in the time-space L¹ norm. -/
theorem density_by_smoothing (H : WeakEquation N μ X u') (K : WeakEquation N' μ Y v')
    (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ) :
    P.map (Statement.densityL1 u' T) = P'.map (Statement.densityL1 v' T) := by
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have h := (weakEquation_iff ha).mp H
  have k := (weakEquation_iff ha).mp K
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have ht := smoothed_observations H ha T F
  rw [via_same_law h k ha] at ht
  exact tendsto_nhds_unique ht (smoothed_observations K ha T F)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.smoothed_observations
#print axioms Manuscript.Mesh.density_by_smoothing

