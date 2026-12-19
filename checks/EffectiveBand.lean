import checks.UniformOnAcceptance

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

open Function (uncurry)
variable {a t x y z d L : ℝ} {i j k n : ℕ} {ω : World} {p q : Mark}
  {I : Finset ℕ} {B : Set ℝ} {F : World → ℝ≥0∞}

variable {μ : State} {U : Rule} {C K v b : ℝ} {u : Coins} {H : Bounds}

open SPDE.Dynkin (root root_nonneg)

lemma pulse_window (a j) (H : Bounds) (v : ℝ) :
    pulse a (grid j)*v ∈ Icc H.c₁ H.c₂ ↔
      v ∈ Icc (H.c₁*(grid j)^γ a) (H.c₂*(grid j)^γ a) := by
  have hp := grid_pos j
  have h := rpow_pos_of_pos hp (γ a)
  rw [pulse,rpow_neg hp.le,mem_Icc,mem_Icc,le_inv_mul_iff₀ h,inv_mul_le_iff₀ h,
    mul_comm _ H.c₁,mul_comm _ H.c₂]

lemma whole_band (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v)
    (hh : pulse a (grid j)*v ∈ Icc H.c₁ H.c₂)
    (hz : z ∈ Icc (radius a j) (2*radius a j)) :
    root a v * z ∈ Icc (small a H * weight a j) (major a H * weight a j) := by
  have h := root_range (H := H) ha hv hh
  have hn := root_nonneg a hv
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_left hz.1 hn),
    (mul_le_mul_of_nonneg_left hz.2 hn).trans ?_⟩
  rw [mul_left_comm,major,mul_comm _ (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h.2 two_pos.le

theorem effective_band (ha : a ∈ Ioo (1:ℝ) 2) (H : Bounds) :
    ∀ᶠ j in atTop, ∀ {v z d}, 0 ≤ v → pulse a (grid j)*v ∈ Icc H.c₁ H.c₂ →
      z ∈ Icc (radius a j) (2*radius a j) → d ∈ Ioc 0 (weight a j / j) →
      Cut.J a d v z = root a v * z - d ∧
      Cut.J a d v z ∈ Icc (small a H/2 * weight a j) (major a H * weight a j) := by
  have hp := small_pos a H
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/small a H))] with j hj v z d hv hh hz hd
  obtain ⟨h₁,h₂⟩ := whole_band (H := H) ha hv hh hz
  have hj' : (0:ℝ) < j := (div_pos two_pos hp).trans_le hj
  have h₃ : d ≤ small a H/2 * weight a j := by
    apply hd.2.trans
    rw [div_le_iff₀ hj',div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ two_pos]
    have hw := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hj) (weight_pos a j).le
    linarith
  have hl : small a H/2 * weight a j ≤ root a v * z - d := by linarith
  have hn := (mul_pos (div_pos hp two_pos) (weight_pos a j)).le.trans hl
  rw [Cut.J,max_eq_left hn]
  exact ⟨rfl,hl,(sub_le_self _ hd.1.le).trans h₂⟩

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.pulse_window
#print axioms StableHeat.Selection.Randomized.whole_band
#print axioms StableHeat.Selection.Randomized.effective_band

