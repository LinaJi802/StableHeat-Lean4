import checks.ExteriorBound


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def advance (a C : ℝ) := C^(1-a)/(a-1)

lemma advance_pos (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) :
    0 < advance a C := div_pos (rpow_pos_of_pos hc _) (sub_pos.mpr ha.1)

lemma shifted_cap (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : k ∈ Ioc 0 (advance a C)) (ht : 0 ≤ t) :
    constantV a C t ≤ (a-1)^(-p a)*(t+k)^(-p a) := by
  have hp := sub_pos.mpr ha.1
  have hh := (le_div_iff₀ hp).mp hk.2
  have h₀ := add_pos_of_nonneg_of_pos ht hk.1
  rw [constantV,← mul_rpow hp.le h₀.le]
  apply rpow_le_rpow_of_nonpos (mul_pos hp h₀) _ (by linarith [one_lt_p ha])
  linarith only [hh]

lemma advance_initial (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C)
    (hk : k ∈ Ioc 0 (advance a C)) :
    C ≤ wall a * k^(-p a) := by
  have h := shifted_cap ha hk (t := 0) le_rfl
  rw [constantV_zero ha.1 hc,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (wall_base ha) (rpow_pos_of_pos hk.1 _).le)

lemma wall_shift_free (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s+k) (ht : 0 < t+k)
    (hu : shield (p a) (3/8) k (wall a) R t y < (a-1)^(-p a)*(t+k)^(-p a)) :
    0 ≤ (shield_classical hs (p a) (3/8) (wall a) R).residual t y := by
  have H := wall_free (R := R) (y := y) ha hs ht (by simpa only [shield,add_zero] using hu)
  rw [shield_heat] at H ⊢
  simpa only [shield,add_zero] using H

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.advance_pos
#print axioms StableHeat.Growth.Sampling.shifted_cap
#print axioms StableHeat.Growth.Sampling.advance_initial
#print axioms StableHeat.Growth.Sampling.wall_shift_free

