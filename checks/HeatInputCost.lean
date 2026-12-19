import checks.SpaceTimeMass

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

def pulseCost (P : Measure Ω) (a τ h : ℝ) (u v : SPDE.Density Ω) (x : ℝ) :=
  ∫ p, ray a τ h u v x p ∂slab P τ

omit [IsProbabilityMeasure P] in
lemma pulseCost_nn (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hh : 0 < h) (τ x : ℝ) : 0 ≤ pulseCost P a τ h u v x :=
  integral_nonneg (ray_nn hx hy hh τ x)

lemma ray_budget (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : 0 < a) (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    Budget (slab P τ) (ray a τ h u v x) (pulseCost P a τ h u v x) := by
  have hb := (panel_budget hx hy hτ).scale
    (rpow_nonneg (div_nonneg Form.Z_pos.le (sqrt_nonneg h)) a)
  have hi : Integrable (ray a τ h u v x) (slab P τ) := by
    refine (hb.mono (ray_meas hx.predictable hy.predictable a τ h).of_uncurry_left
      (ae_of_all _ (ray_nn hx hy hh τ x)) ?_).int
    filter_upwards with p
    have hp := heat_pos (Physical.lag_pos hh τ p.1.2) x p.2
    have he := Physical.heat_cap hh (Physical.lag_ge τ h p.1.2) x p.2
    rw [abs_of_pos hp] at he
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hp.le he ha.le) (panel_nn hx hy p)
  exact ⟨ae_of_all _ (ray_nn hx hy hh τ x),hi,le_rfl⟩

lemma pulseCost_eq (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : 0 < a) (hτ : 0 ≤ τ) (hh : 0 < h) (x : ℝ) :
    pulseCost P a τ h u v x =
      ∫ w, ∫ s in Ioc (0:ℝ) τ, ∫ y, heatTest (τ+h-s) x y ^ a *
        (u s w y + v s w y) ∂volume ∂volume ∂P := by
  have hi := (ray_budget hx hy ha hτ hh x).int
  rw [pulseCost,slab,integral_prod _ hi,SPDE.clock,integral_prod _ hi.integral_prod_left]
  refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp only [ray,panel,Physical.lag_eq hr.2]

end Details

end Manuscript

#print axioms Manuscript.Details.pulseCost_nn
#print axioms Manuscript.Details.ray_budget
#print axioms Manuscript.Details.pulseCost_eq

