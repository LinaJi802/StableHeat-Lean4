import checks.SmoothCompactSequence

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem compact_bb (hc : Continuous φ) (hp : HasCompactSupport φ) : BB φ := by
  obtain ⟨C,hc'⟩ := hp.exists_bound_of_continuous hc
  exact ⟨hc.measurable, C, fun x => by rw [← Real.norm_eq_abs]; exact hc' x⟩

theorem regularized_distance (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hφ : BB φ) (hψ : BB ψ) (hc : Continuous ψ) :
    Tendsto (fun n => ∫ x, |φ x - regularize ψ n x| ∂ν) atTop
      (𝓝 (∫ x, |φ x - ψ x| ∂ν)) := by
  obtain ⟨B,hb⟩ := hφ.bound
  obtain ⟨C,hc'⟩ := hψ.bound
  refine tendsto_integral_of_dominated_convergence (fun _ => B+C)
    (fun n => (hφ.sub (compact_bb (regularize_test hψ n).1.continuous
      (regularize_test hψ n).2)).norm.meas.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => (tendsto_const_nhds.sub (regularize_limit hc x)).abs)
  rw [Real.norm_eq_abs,abs_abs]
  exact (abs_sub _ _).trans (add_le_add (hb x) (regularize_bound hc' n x))

theorem distance_abs (ν : Measure ℝ) [IsFiniteMeasure ν] (hφ : Data φ) (hψ : BB ψ) :
    (∫ x, |φ x - (|ψ x|)| ∂ν) ≤ ∫ x, ‖φ x - ψ x‖ ∂ν := by
  refine integral_mono (bb_integrable ν ((hφ.toBB.sub hψ.norm).norm))
    ((bb_integrable ν (hφ.toBB.sub hψ)).norm) fun x => ?_
  change |φ x - (|ψ x|)| ≤ ‖φ x - ψ x‖
  rw [Real.norm_eq_abs]
  simpa only [abs_of_nonneg (hφ.nn x)] using abs_abs_sub_abs_le (φ x) (ψ x)

end Details

end Manuscript

#print axioms Manuscript.Details.compact_bb
#print axioms Manuscript.Details.regularized_distance
#print axioms Manuscript.Details.distance_abs

