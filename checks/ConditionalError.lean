import checks.BorelTransformErrors
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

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

theorem conditional_error {F G : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P)
    (hm : ℱ s ≤ m) :
    (∫ ω, |(P[F | ℱ s]) ω - (P[G | ℱ s]) ω| ∂P) ≤ ∫ ω, |F ω - G ω| ∂P := by
  have ht := norm_condExp_le (μ := P) (m := ℱ s) (F - G)
  have hj := condExp_sub hF hG (ℱ s)
  have hx := integral_mono_ae integrable_condExp.norm integrable_condExp ht
  rw [integral_condExp hm] at hx
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hx
  filter_upwards [hj] with ω hω
  rw [hω,Pi.sub_apply,Real.norm_eq_abs]

theorem transform_conditional_error (h : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (s : ℝ) (ht : 0 ≤ t) (hp : Data φ) (hq : Data ψ) :
    (∫ ω, |(P[(fun w => transform φ (X t w)) | ℱ s]) ω -
      (P[(fun w => transform ψ (X t w)) | ℱ s]) ω| ∂P) ≤ ∫ x, |φ x - ψ x| ∂evolved μ t :=
  (conditional_error (h.transform_integrable ht hp.meas hp.nn)
    (h.transform_integrable ht hq.meas hq.nn) (ℱ.le s)).trans (transform_error h ha ht hp hq)

end Details

end Manuscript

#print axioms Manuscript.Details.conditional_error
#print axioms Manuscript.Details.transform_conditional_error

