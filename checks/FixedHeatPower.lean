import checks.HeatTerminalBound
import checks.FixedHeatEquation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}

def staticRay (a h x : ℝ) (u v : SPDE.Density Ω) (p : (Ω × ℝ) × ℝ) :=
  heatTest h x p.2 ^ a * panel u v p

lemma static_meas (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v) (a h x) :
    Measurable (staticRay a h x u v) := by
  unfold staticRay
  refine Measurable.mul ?_ (panel_meas hu hv)
  unfold heatTest Heat.K
  fun_prop

lemma static_budget (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : 0 < a) (hT : 0 ≤ T) (hh : 0 < h) (x : ℝ) :
    Budget (slab P T) (staticRay a h x u v) ((Form.Z/√h)^a * (2*mass μ*T)) := by
  apply ((panel_budget hx hy hT).scale
    (rpow_nonneg (div_nonneg Form.Z_pos.le (sqrt_nonneg h)) a)).mono
    (static_meas hx.predictable hy.predictable _ _ _)
    (ae_of_all _ fun p => mul_nonneg (rpow_nonneg (Jump.heat_pos hh x p.2).le _)
      (panel_nn hx hy p))
  filter_upwards with p
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow (Jump.heat_pos hh x p.2).le (K_bound hh _) ha.le) (panel_nn hx hy p)

theorem fixed_heat_power (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : 0 < a) (hT : 0 ≤ T) (hh : 0 < h) (x : ℝ) :
    (∫⁻ w, ∫⁻ r in Ioc (0:ℝ) T, ∫⁻ y, ENNReal.ofReal
      (heatTest h x y ^ a * (u r w y+v r w y)) ∂volume ∂volume ∂P) ≤
      ENNReal.ofReal ((Form.Z/√h)^a * (2*mass μ*T)) := by
  have hb := (static_budget hx hy ha hT hh x).cap
  have hm := (static_meas hx.predictable hy.predictable a h x).ennreal_ofReal
  rw [slab,lintegral_prod _ hm.aemeasurable,SPDE.clock,
    lintegral_prod _ hm.lintegral_prod_right'.aemeasurable] at hb
  exact hb

end Details

end Manuscript

#print axioms Manuscript.Details.static_meas
#print axioms Manuscript.Details.static_budget
#print axioms Manuscript.Details.fixed_heat_power

