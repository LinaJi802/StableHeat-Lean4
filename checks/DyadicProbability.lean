import StableHeat.Bands.Bounds

noncomputable section
namespace StableHeat.Bands
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a h s τ b c C Q d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
    {X Y : Path Ω} {u v : Density Ω} {μ : State}
variable (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ)
include hx hy ha hτ

/-- The precise power exponents for the two ranges of (2.25).
The first constant is independent of the exponent chosen for the second range. -/
theorem dyadic_probability :
    ∃ C > 0, ∀ d > (0:ℝ), ∃ D > 0, ∀ s ≥ τ, ∀ h > 0, ∀ x r, 0 < r →
      let A := amount X Y s h x
      let b₀ := h ^ γ a
      let p := P.real {w | r/2 < A w ∧ A w ≤ r}
      (b₀ ≤ r → p ≤ C*r^(q a (Lambda a))) ∧
        (r < b₀ → p ≤ D*b₀^(q a (Lambda a))*(b₀/r)^(d/2)) := by
  obtain ⟨C,hC,hc⟩ := windows hx hy ha hτ
  refine ⟨C,hC,fun d hd => ?_⟩
  obtain ⟨K,hK,hk⟩ := log_power (Geometric.time_pos ha) (half_pos hd)
  refine ⟨C*K,mul_pos hC hK,fun s hs h hh x r hr => ?_⟩
  have hw := hc s hs h hh x
  refine ⟨hw.big r,fun hb => ?_⟩
  apply (hw.small r ⟨hr,hb.le⟩).trans
  refine (mul_le_mul_of_nonneg_left (hk _ ((one_le_div hr).mpr hb.le))
    (mul_nonneg hC.le (rpow_nonneg (rpow_nonneg hh.le _) _))).trans_eq ?_
  dsimp only [Qr]
  ring

end StableHeat.Bands

#print axioms StableHeat.Bands.dyadic_probability

