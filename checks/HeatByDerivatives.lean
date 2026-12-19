import checks.DifferentiateDeficit

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

/-- Integrate the two-variable drift identity in physical time. -/
theorem derivative_by_drift (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (ht : τ ≤ T) (hh : h ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deficit q τ T P X Y u v)
      (flux q τ T P a u v h - deltaF q τ T P X Y h) h := by
  have he := Manuscript.Details.subinterval_drift q hx hy ha hτ ⟨ht,le_rfl⟩ hh
  have hi := (Manuscript.Details.score_integral_deriv q hx hy hτ (le_refl T) hh).1
  have hj := (Manuscript.Details.accumulated_control q hx hy ha hτ (le_refl T) hh).1
  rw [integral_add hi hj] at he
  rw [flux,Balance.amount,deltaF,he,show ∀ x y : ℝ, y-(x+y) = -x from by intros; ring]
  exact deficit_partial q hx hy hτ T hh

/-- On each strictly positive interval apply the classical fundamental
theorem of calculus, retaining continuity at the upper endpoint 1. -/
lemma heat_increment {D F J : ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hc : ContinuousOn D (Icc x 1)) (hf : IntegrableOn F (Ioc 0 1))
    (hj : IntegrableOn J (Ioc x 1))
    (hd : ∀ h ∈ Ioo (0:ℝ) 1, HasDerivAt D (J h - F h) h) :
    D y + (∫ h in Ioc x y, F h) = D x + ∫ h in Ioc x y, J h := by
  have hi := hj.mono_set (Ioc_subset_Ioc_right hy)
  have hb := hf.mono_set (Ioc_subset_Ioc hx.le hy)
  have hv : IntervalIntegrable (fun h => J h - F h) volume x y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mpr (hi.sub hb)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (hc.mono (Icc_subset_Icc_right hy))
    (fun h hh => hd h ⟨hx.trans hh.1,hh.2.trans_le hy⟩) hv
  rw [intervalIntegral.integral_of_le hxy,integral_sub hi hb] at he
  linarith only [he]

end StableHeat.Physical

#print axioms StableHeat.Physical.derivative_by_drift
#print axioms StableHeat.Physical.heat_increment

