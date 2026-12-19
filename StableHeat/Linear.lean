import StableHeat.Linear.Supersolution
import StableHeat.Linear.Time

/-!
# Lemma 2.4

This argument allows every positive Gaussian width. The bound is uniform
over all initial times, shifts, masses and classical subsolutions in the lemma.
-/
noncomputable section
namespace StableHeat
open Real Set Heat
variable {a s η c c' t H L D d : ℝ} {u : SpaceTime}

namespace Linear

lemma scale_initial (hH : 0 < H) (he : H = s+η) (hc : 0 < c') (hd : d ≤ 1/c')
    (hD : 0 ≤ D)
    (hi : ∀ x, u s x ≤ D*H^(-p a)*exp (-(x^2)/(c'*H))) (x) :
    scaled a H η u 1 x ≤ D*E d x := by
  rw [scaled,mul_one,show H-η=s by linarith only [he]]
  apply (mul_le_mul_of_nonneg_left (hi (√H*x)) (rpow_nonneg hH.le _)).trans
  rw [mul_pow,sq_sqrt hH.le,show -(H*x^2)/(c'*H) = -(1/c')*x^2 by field_simp,
    rpow_neg hH.le,← mul_assoc,mul_left_comm (H^p a) D,
    mul_inv_cancel₀ (rpow_pos_of_pos hH _).ne',mul_one]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) (sq_nonneg _))) hD

lemma undo (hH : 0 < H) (ht : 0 < t+η) (M x : ℝ)
    (h : scaled a H η u ((t+η)/H) (x/√H) ≤ M*D*((t+η)/H)^(-(Lambda a+1/2))) :
    u t x ≤ M*D*H^(ρ a (Lambda a))*(t+η)^(-(Lambda a+1/2)) := by
  rw [scaled,mul_div_cancel₀ _ hH.ne',add_sub_cancel_right,
    mul_div_cancel₀ _ (sqrt_pos_of_pos hH).ne',div_rpow ht.le hH.le,
    rpow_neg hH.le,div_inv_eq_mul] at h
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hH (p a))
  refine h.trans_eq ?_
  rw [ρ,rpow_sub hH]
  have hn := (rpow_pos_of_pos hH (p a)).ne'
  field_simp

end Linear

open Linear

/-- The pointwise version of the supremum estimate (eq:linear). -/
theorem linear (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hc' : 0 < c') :
    ∃ M > 0, ∀ s > 0, ∀ η ≥ 0, ∀ H : ℝ, H = s+η → ∀ L : ℝ, c ≤ L * H^γ a →
    ∀ D : ℝ, ∀ u : SpaceTime, ∀ h : ClassicalHeat s u,
    (∀ r ≥ s, ∀ x, 0 ≤ u r x) → UpperOnStrips s u →
    (∀ r > s, ∀ x, h.residual r x ≤ -(a*pointV a L (r+η) x^(a-1)*u r x)) →
    (∀ x, u s x ≤ D*H^(-p a)*exp (-(x^2)/(c'*H))) →
    ∀ t ≥ s, ∀ x, |u t x| ≤ M*D*H^(ρ a (Lambda a))*(t+η)^(-Lambda a-1/2) := by
  let d := min (1/c') (1/3)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  obtain ⟨M,hM,hm⟩ := normalized ha hc hd (min_lt_of_right_lt (by norm_num))
  refine ⟨M,hM,fun s hs η hη H he L hL D u h hn hb hu hi t ht x => ?_⟩
  have hH : 0 < H := he.symm ▸ add_pos_of_pos_of_nonneg hs hη
  have hD : 0 ≤ D := by
    have h₁ := (hn s le_rfl 0).trans (hi 0)
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h₁ (exp_pos _))
      (rpow_pos_of_pos hH _)
  have hl := nonneg_of_mul_nonneg_left (hc.le.trans hL) (rpow_pos_of_pos hH _)
  have h₀ : 1 ≤ (t+η)/H := (one_le_div hH).mpr (by linarith only [he,ht])
  rw [abs_of_nonneg (hn t ht x),show -Lambda a-1/2 = -(Lambda a+1/2) by ring]
  refine undo hH (add_pos_of_pos_of_nonneg (hs.trans_le ht) hη) M x ?_
  exact hm _ hL _ hD _ (scale a hH he h) (scale_bound a hH he hb)
    (scale_initial hH he hc' (min_le_left _ _) hD hi)
    (fun _ hr => scale_sub ha hH he hl h hu hr) _ h₀ _

end StableHeat
