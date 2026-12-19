import checks.SpatialPowerWeight
import StableHeat.High.Source

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
open Bands Jump

lemma pulseCost_meas (P : Measure Ω) [IsProbabilityMeasure P]
    (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v) (a τ h : ℝ) :
    Measurable (pulseCost P a τ h u v) :=
  (ray_meas hu hv a τ h).stronglyMeasurable.integral_prod_right'.measurable

lemma reverse_budget {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]
    {ν : Measure S} {ξ : Measure R} [SFinite ν] [SFinite ξ]
    {F : R → S → ℝ} {A : S → ℝ} (hm : Measurable (uncurry F))
    (hn : ∀ x p, 0 ≤ F x p) (hb : Budget ν A B)
    (he : ∀ p, Budget ξ (fun x => F x p) (A p)) :
    Budget ξ (fun x => ∫ p, F x p ∂ν) B := by
  have h : Budget (ν.prod ξ) (fun z => F z.2 z.1) B :=
    Budget.prod (hm.comp measurable_swap) (ae_of_all _ fun z => hn z.2 z.1) hb (ae_of_all _ he)
  exact h.integrate

omit [IsProbabilityMeasure P] in
lemma ray_slice (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : 0 < a) (hh : 0 < h) (τ : ℝ) (p : (Ω × ℝ) × ℝ) :
    Budget spatialWeight (fun x => ray a τ h u v x p)
      (powerConstant a * (reflected a τ h p.1.2 * panel u v p)) := by
  have hs := (weighted_power ha (Physical.lag_pos hh τ p.1.2) p.2).scale (panel_nn hx hy p)
  rw [← mul_assoc, mul_comm _ (panel u v p)]
  exact hs.transfer (ae_of_all _ fun x => mul_comm _ _)

theorem pulseCost_budget (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    Budget spatialWeight (pulseCost P a τ h u v)
      (powerConstant a * (2 * mass μ * reflectedArea a τ h)) := by
  have hp := zero_lt_one.trans ha.1
  have hf := panel_weight hx hy (reflected_meas a τ h)
    (fun r => (reflected_pos hh a τ r).le) (reflected_budget ha hτ hh).int
  exact reverse_budget (ray_meas hx.predictable hy.predictable a τ h)
    (ray_nn hx hy hh τ) (hf.scale (powerConstant_pos hp).le) (ray_slice hx hy hp hh τ)

end Details

end Manuscript

#print axioms Manuscript.Details.pulseCost_meas
#print axioms Manuscript.Details.reverse_budget
#print axioms Manuscript.Details.ray_slice
#print axioms Manuscript.Details.pulseCost_budget

