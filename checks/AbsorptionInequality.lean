import StableHeat.Pointwise.Physical
import StableHeat.Absorb.Flux

noncomputable section
namespace StableHeat.Physical
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Bands Jump
variable (q : Tune) {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a τ T h : ℝ} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

/-- Combine the pointwise derivative with the absorbed jump term and
display both powers and the remaining mean in the form of (2.38).
The same error constant works for all positive cutoffs and all L ≥ 1. -/
theorem absorption_inequality (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) :
    ∃ C > 0, ∀ e : Tune, ∀ h ∈ Ioo (0:ℝ) 1, h^γ a ≤ e.δ →
      let D := deficit e τ T P X Y u v
      let k := price a * e.δ ^ (1-a) * h^((1-a)/2)
      let R := e.meanR spatialWeight T P τ a h u v
      let err := C*h^((1-a)/2)*e.δ^(2+Qr a-a)*e.L^(1+Qr a-a) + C*R
      score e T P X Y T h - score e T P X Y τ h ≤ -deriv D h + k*D h + err := by
  obtain ⟨C,hC,hc⟩ := Tune.absorption T hx hy ha hτ
  have hp := unitCap_pos T
  let B := max (unitCap T*C) (unitCap T*512)
  refine ⟨B,lt_max_of_lt_left (mul_pos hp hC),fun e h hh hd => ?_⟩
  have hm := e.meanR_nn spatialWeight T hx hy hτ.le hh.1
  have he := ((physical_pointwise e hx hy ha hτ.le ht).2.2.2 h hh).2
  have hf := hc e h (Ioo_subset_Ioc_self hh) hd
  have hx' : e.residual C T a P τ u v h ≤
      B*heatPow a h*e.scale a + B*e.mean P τ T a u v h := by
    rw [Tune.residual,mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (heatPow_pos a hh.1).le) (e.scale_pos a).le
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hm
  dsimp only
  rw [he,add_assoc,mul_assoc (B*_) (e.δ^_)]
  exact add_le_add le_rfl (hf.trans (add_le_add le_rfl hx'))

end StableHeat.Physical

#print axioms StableHeat.Physical.absorption_inequality

