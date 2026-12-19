import checks.HeatInputCost
import StableHeat.Jump.Spatial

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

lemma pulse_input (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : 1 < a) (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    inputPower P a τ (pulse a τ h x u v) ≤ ENNReal.ofReal (pulseCost P a τ h u v x) := by
  have hc := (ray_budget hx hy (zero_lt_one.trans ha) hτ hh x).cap
  have hm : Measurable (ray a τ h u v x) :=
    (ray_meas hx.predictable hy.predictable a τ h).of_uncurry_left
  rw [slab,lintegral_prod _ hm.ennreal_ofReal.aemeasurable,SPDE.clock,
    lintegral_prod _ (hm.ennreal_ofReal.lintegral_prod_right').aemeasurable] at hc
  refine le_trans (lintegral_mono fun w => lintegral_mono fun r => lintegral_mono fun y => ?_) hc
  apply ENNReal.ofReal_le_ofReal
  change |Jump.minus a (Physical.lag τ h r) x (u r w) (v r w) y| ^ a ≤ _
  rw [Jump.minus_eq a (Physical.lag_pos hh _ _)]
  exact mul_le_mul_of_nonneg_left (coeff_sum ha (hx.nonneg _ _ _) (hy.nonneg _ _ _))
    (rpow_nonneg (heat_pos (Physical.lag_pos hh _ _) _ _).le _)

def noiseConstant (a : ℝ) := 1 + 4^a/(a-1)
lemma noiseConstant_pos (ha : 1 < a) : 0 < noiseConstant a := by
  have := sub_pos.mpr ha
  unfold noiseConstant
  positivity

theorem pulse_bound (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    Budget P (fun w => |M h x (X τ w)-M h x (Y τ w)|)
      (noiseConstant a * pulseCost P a τ h u v x ^ (1/a)) := by
  have he := pulse_input hx hy ha.1 hτ hh x
  apply (weak_terminal ha hτ (pulse_predictable hx.predictable hy.predictable a τ h x)
    (he.trans_lt ENNReal.ofReal_lt_top) (pulse_noise hx hy ha hτ hh x)).bigger
  have hp := zero_lt_one.trans ha.1
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (pulseCost_nn hx hy hh τ x)] at hb
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow ENNReal.toReal_nonneg hb (by positivity))
    (noiseConstant_pos ha.1).le

theorem backward_weakLp (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    (∫ w, |M h x (X τ w)-M h x (Y τ w)| ∂P) ≤ noiseConstant a *
      (∫ w, ∫ s in Ioc (0:ℝ) τ, ∫ y, heatTest (τ+h-s) x y ^ a *
        (u s w y + v s w y) ∂volume ∂volume ∂P) ^ (1/a) := by
  rw [← pulseCost_eq hx hy (zero_lt_one.trans ha.1) hτ hh x]
  exact (pulse_bound hx hy ha hτ hh x).le

end Details

end Manuscript

#print axioms Manuscript.Details.pulse_input
#print axioms Manuscript.Details.noiseConstant_pos
#print axioms Manuscript.Details.pulse_bound
#print axioms Manuscript.Details.backward_weakLp

