import checks.DensityBands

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

/-- Equation (2.26), with no restriction on the size of K h^γ.
The dependence on K is explicit. -/
theorem neighbor_scale (hc : 0 < c) :
    ∃ C > 0, ∀ K ≥ (1:ℝ), ∀ s ≥ τ, ∀ h > 0, ∀ x,
      let E := {w | amount X Y s h x w ≤ K*h^γ a}
      IntegrableOn (amount X Y s (c*h) x) E P ∧
      (∫ w in E, amount X Y s (c*h) x w ∂P) ≤
        C * K^(1+q a (Lambda a)) * h^(Lambda a) := by
  obtain ⟨C,hC,hu⟩ := neighbor_direct hx hy ha hτ hc
  refine ⟨C,hC,fun K hK s hs h hh x => ?_⟩
  have hh₀ : h^γ a ≤ K*h^γ a := le_mul_of_one_le_left (rpow_nonneg hh.le _) hK
  have hm : Measurable (amount X Y s h x) :=
    (heat_meas hx (hτ.le.trans hs) hh x).add (heat_meas hy (hτ.le.trans hs) hh x)
  have he := measurableSet_le hm (measurable_const (a := K*h^γ a))
  obtain ⟨hi,hb⟩ := hu s hs h hh _ hh₀ x
  dsimp only
  rw [← integrable_indicator_iff he,← integral_indicator he]
  refine ⟨hi,hb.trans_eq ?_⟩
  rw [mul_rpow (zero_le_one.trans hK) (rpow_nonneg hh.le _),← rpow_mul hh.le,
    (scaling_identities (l := Lambda a) ha).1,← mul_assoc]

end StableHeat.Bands

#print axioms StableHeat.Bands.neighbor_scale

