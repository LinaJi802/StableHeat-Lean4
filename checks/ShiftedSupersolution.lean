import checks.BarrierReaction


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma shifted_super (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s+k) (ht : 0 < t+k)
    (hd : d = 0 ∨ d = 3/8) :
    0 ≤ (shield_classical hs (p a) d (wall a) R).residual t y +
      (shield (p a) d k (wall a) R t y)^a := by
  rcases hd with rfl|rfl
  · apply shield_large ha hs ht _ (by constructor <;> norm_num)
    simp only [shield,neg_zero,zero_mul,zero_div,exp_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (wall_base ha) (rpow_pos_of_pos ht _).le
  rcases lt_or_ge (shield (p a) (3/8) k (wall a) R t y) ((a-1)^(-p a)*(t+k)^(-p a)) with h|h
  · exact add_nonneg (wall_shift_free ha hs ht h) (rpow_nonneg
      (shield_nn (wall_pos ha).le ht _ _ _ _) _)
  exact shield_large ha hs ht _ (by constructor <;> norm_num) h

theorem shifted_sum (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s+k) (ht : 0 < t+k)
    (hd : d = 0 ∨ d = 3/8) (hs' : 0 < s+h) (ht' : 0 < t+h) (hc : 0 ≤ C) :
    0 ≤ (shield_classical hs' (1/2) (1/2) C 0).residual t y +
      (shield_classical hs (p a) d (wall a) R).residual t y +
      (shield (1/2) (1/2) h C 0 t y + shield (p a) d k (wall a) R t y)^a := by
  have h₁ : (shield_classical hs' (1/2) (1/2) C 0).residual t y = 0 := by
    rw [shield_heat]
    ring
  rw [h₁,zero_add]
  exact (shifted_super (R := R) (y := y) ha hs ht hd).trans (add_le_add le_rfl
    (rpow_le_rpow (shield_nn (wall_pos ha).le ht _ _ _ _)
      (le_add_of_nonneg_left (shield_nn hc ht' _ _ _ _)) (zero_le_one.trans ha.1.le)))

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.shifted_super
#print axioms StableHeat.Growth.Sampling.shifted_sum

