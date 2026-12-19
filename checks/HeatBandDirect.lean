import checks.DensityInterface
import StableHeat.Bands.Windows

/-! Individual heat windows from the two parts of Lemma 2.6. -/
noncomputable section

namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE
variable {a h s τ b C Q : ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

theorem heat_windows_direct (hx : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ x, Windows P (heat X s h x) (h^γ a) (Qr a) (Dr a) C := by
  obtain ⟨K,hK,hk⟩ := hx.joint_direct ha zero_lt_one 0 hτ
  obtain ⟨D,hD,hd⟩ := hx.very_small_direct ha hτ
  refine ⟨max (K*2/exp (-1)) D,lt_max_of_lt_right hD,fun s hs h hh x => ?_⟩
  have hm := heat_meas hx (hτ.le.trans hs) hh x
  have hp := rpow_pos_of_pos hh (γ a)
  refine ⟨hm,fun t ht => ?_,fun t ht => ?_⟩
  · have he := (hk s hs h hh t ht x x (by simp)).1 h ⟨hh,le_rfl⟩
    rw [JointBound,one_mul] at he
    exact (large_window (Q := Qr a) (hp.trans_le ht) hm (heat_nn _ _ hh _)
      he.1 he.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (rpow_nonneg (hp.le.trans ht) _))
  · have he := hd s hs h hh t ht x
    rw [← unit_power ha hh,← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hp.le _))
      (rpow_nonneg (add_nonneg zero_le_one (log_nonneg ((one_le_div ht.1).mpr ht.2))) _))

end StableHeat.Bands

#print axioms StableHeat.Bands.heat_windows_direct

