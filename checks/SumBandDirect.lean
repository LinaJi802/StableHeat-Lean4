import checks.BandThree
import checks.SmallWindowChain

/-! Combining the two estimates (U83–U84) for the sum of the heat averages. -/
noncomputable section

namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE
variable {a h s τ b C Q : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

theorem windows_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ x, Windows P (amount X Y s h x) (h^γ a) (Qr a) (Dr a) C := by
  obtain ⟨C,hC,hc⟩ := Manuscript.Details.three_windows hx hy ha hτ
  obtain ⟨D,hD,hd⟩ := Manuscript.Details.small_windows hx hy ha hτ
  let L := D*(1+logCost (Dr a))
  refine ⟨max C L,lt_max_of_lt_left hC,?_⟩
  intro s hs h hh x
  have hp := rpow_pos_of_pos hh (γ a)
  refine ⟨(heat_meas hx (hτ.le.trans hs) hh x).add
    (heat_meas hy (hτ.le.trans hs) hh x),?_,?_⟩
  · intro b hb
    obtain ⟨_,h₁,h₂,h₃⟩ := hc s hs h hh b hb x (amount X Y s h x) (by simp)
    exact ((h₁.trans h₂).trans h₃).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (hp.le.trans hb) _))
  intro b hb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd s hs h hh b hb x
  rw [unit_power ha hh]
  exact (((h₁.trans_eq h₂).trans h₃).trans h₄).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C L)
      (rpow_nonneg hh.le _)) (rpow_nonneg (add_nonneg zero_le_one
        (log_nonneg ((one_le_div hb.1).mpr hb.2))) _))

end StableHeat.Bands

#print axioms StableHeat.Bands.windows_direct

