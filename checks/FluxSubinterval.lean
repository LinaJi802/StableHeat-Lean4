import checks.ScoreDerivative
import checks.SetupHessian
import checks.PriceByHessian

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)

def accumulated (T : ℝ) (P : Measure Ω) (a : ℝ) (u v : SPDE.Density Ω)
    (τ s r : ℝ) := ∫ z in Ioc τ s, priced q T P a u v z r

theorem accumulated_control (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hs : s ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun r => priced q T P a u v r h) (Ioc τ s) ∧
    ContinuousAt (accumulated q T P a u v τ s) h := by
  let c := spatialWeight.real univ * (unitCap T * (5*chargeCap q a (h/2) (2*mass μ)))
  let F := fun k r => priced q T P a u v r k
  have hc : 0 ≤ c := mul_nonneg measureReal_nonneg
    (mul_nonneg (unitCap_pos T).le (chargeCap_budget q hx hy hτ (half_pos hh.1)).pos)
  have hm (r) : Measurable (F r) :=
    mpriced q T P a hx.predictable hy.predictable measurable_id' measurable_const
  have hu : ∀ᵐ z ∂volume.restrict (Ioc τ s), ControlledAt h (fun r => F r z) c := by
    filter_upwards [Measure.ae_ae_of_ae_prod (Bands.time_slices hx hτ s),
      Measure.ae_ae_of_ae_prod (Bands.time_slices hy hτ s),ae_restrict_mem measurableSet_Ioc]
        with z hh₁ hh₂ hz
    exact priced_control_hessian q hx hy ha hh ⟨hτ.trans hz.1.le,hz.2.trans hs⟩ hh₁ hh₂
  refine ⟨(integrable_const c).mono' (hm h).aestronglyMeasurable ?_,
    (constant_control hh hm hu hc).cont⟩
  filter_upwards [hu] with r hr
  rw [Real.norm_eq_abs]
  exact hr.bound h ⟨(half_lt_self hh.1).le,hh.2.le⟩

lemma accumulated_int (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hs : τ ≤ s) (ht : 0 < t) (hr : t ≤ r) :
    IntegrableOn (accumulated q T P a u v τ s) (Ioc t r) :=
  ((setup_hessian q T hx hy ha).rectangle_int hτ hs ht hr).integral_prod_right

end Details

end Manuscript

#print axioms Manuscript.Details.accumulated_control
#print axioms Manuscript.Details.accumulated_int

