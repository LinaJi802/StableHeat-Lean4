import checks.TransformDifference
import checks.BorelMeanLaw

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

theorem normDifferenceData (hp : Data φ) (hq : Data ψ) :
    Data (fun x => |φ x - ψ x|) :=
  ⟨(hp.toBB.sub hq.toBB).norm,fun _ => abs_nonneg _⟩

theorem transform_error (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (ht : 0 ≤ t) (hp : Data φ) (hq : Data ψ) :
    (∫ ω, |transform φ (X t ω) - transform ψ (X t ω)| ∂P) ≤
      ∫ x, |φ x - ψ x| ∂evolved μ t := by
  have hd := normDifferenceData hp hq
  rw [← mean_evolved h ha ht hd]
  exact integral_mono
    ((h.transform_integrable ht hp.meas hp.nn).sub (h.transform_integrable ht hq.meas hq.nn)).abs
    (h.eval_integrable ht hd) fun _ => transform_difference _ hp hq hd.toBB fun _ => le_rfl

theorem evolved_transform_error (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hst : s ≤ t) (hp : Data φ) (hq : Data ψ) :
    (∫ ω, |transform (functionV a φ (t-s)) (X s ω) -
      transform (functionV a ψ (t-s)) (X s ω)| ∂P) ≤ ∫ x, |φ x - ψ x| ∂evolved μ t := by
  have hd := normDifferenceData hp hq
  have hv := hd.propagate (t-s)
  have hp' := hp.sol ha (t-s)
  have hq' := hq.sol ha (t-s)
  rw [← mean_semigroup h ha hs hst hd]
  exact integral_mono
    ((h.transform_integrable hs hp'.meas hp'.nn).sub (h.transform_integrable hs hq'.meas hq'.nn)).abs
    (h.eval_integrable hs hv) fun _ =>
      transform_difference _ hp' hq' hv.toBB (hp.distance hq ha (t-s))

end Details

end Manuscript

#print axioms Manuscript.Details.normDifferenceData
#print axioms Manuscript.Details.transform_error
#print axioms Manuscript.Details.evolved_transform_error

