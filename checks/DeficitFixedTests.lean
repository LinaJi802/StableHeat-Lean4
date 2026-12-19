import checks.IntegrableAtZero
import checks.HeatByDerivatives

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

theorem derivative_from_fixed_tests (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deficit q τ T P X Y u v)
      (flux q τ T P a u v h - deltaF q τ T P X Y h) h := by
  have he := (static_subinterval q hx hy ha hτ ht le_rfl hh).2.2
  rw [flux,Balance.amount,deltaF,he,show ∀ x y : ℝ, y-(x+y) = -x from by intros; ring]
  exact deficit_partial q hx hy hτ T hh

theorem velocity_from_fixed_tests (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) :
    AbsolutelyContinuousOnInterval (fun r => score q T P X Y r h) τ T ∧
    ∀ᵐ r ∂volume.restrict (Ioc τ T), HasDerivAt (fun z => score q T P X Y z h)
      (deriv (score q T P X Y r) h + priced q T P a u v r h) r := by
  have hf := static_subinterval q hx hy ha hτ ht le_rfl hh
  refine from_intervals ht (g := fun r => deriv (score q T P X Y r) h + priced q T P a u v r h)
    (hf.1.add hf.2.1) ?_
  intro r hr
  obtain ⟨hi,hj,hk⟩ := static_subinterval q hx hy ha hτ hr.1 hr.2 hh
  exact hk.trans (integral_add hi hj).symm

end StableHeat.Physical

#print axioms StableHeat.Physical.derivative_from_fixed_tests
#print axioms StableHeat.Physical.velocity_from_fixed_tests

