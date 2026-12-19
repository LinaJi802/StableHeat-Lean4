import checks.DerivativeScalePrice

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}

theorem small_test_pair (ha : a ∈ Ioo (1:ℝ) 2) (hb : 0 < b) (μ : SPDE.State) :
    ∃ C > 0, ∀ {ε h L T : ℝ} {f : ℝ → ℝ}, 0 < ε → ε ≤ h → h ≤ 1 →
      1 ≤ T → 0 ≤ L → Gaussian b L f → ∀ x,
      let m := pulse a ε
      let j := test a h f
      obs μ x (fun z => Y a m j T z - Y a m zero T z) ≤ C*L*(h/T)^ρ a (Lambda a) ∧
      exp (-(C*L^(a-1))) * obs μ x (B a m zero T) ≤ obs μ x (B a m j T) := by
  obtain ⟨M⟩ := model ha
  let R := max 1 (1/b)
  have hr : 1 ≤ R := le_max_left _ _
  obtain ⟨D,hD,hb'⟩ := obs_B_by_price ha hb
  let C := max (M.responseC R * mass μ) D
  have hl : D ≤ C := le_max_right _ _
  refine ⟨C,hD.trans_le hl,?_⟩
  intro ε h L T f he hh _hh' ht hL hf x
  have h₀ := zero_lt_one.trans_le ht
  have hp := he.trans_le hh
  have J : Local a R L h (test a h f) :=
    local_test hb hr (le_max_right _ _) hf.1 hL hf.2 hp
  have hy := (M.obs_Y_change he hh data_zero J ht μ x).2
  have hu := hb' he hh hL hf data_zero T h₀ μ x
  unfold withTest at hu
  have hz : (fun y => zero y + test a h f y) = test a h f := by ext; simp [zero]
  rw [hz] at hy hu
  refine ⟨hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hL) (by positivity)),le_trans ?_ hu⟩
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hl (by positivity))))
    (obs_nn _ _ (terminal_data ha he h₀ data_zero))

end StableHeat.Mix

#print axioms StableHeat.Mix.small_test_pair


