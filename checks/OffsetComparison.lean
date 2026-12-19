import checks.ShiftedSupersolution


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

theorem shifted_exterior {C₀ : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Continuous g)
    (hs : 0 < s) (hh : 0 < h) (hc : 0 ≤ C)
    (h₀ : 0 < C₀) (hC : ∀ y, f y ≤ C₀) (hk : k ∈ Ioc 0 (advance a C₀))
    (hi : ∀ y, 0 ≤ g y → functionV a f s y ≤ shield (1/2) (1/2) h C 0 s y)
    (hb : ∀ y, g y = 0 → y = R) (ht : s ≤ t) (hx : 0 ≤ g x) :
    functionV a f t x ≤ shield (1/2) (1/2) h C 0 t x +
      shield (p a) (3/8) k (wall a) R t x := by
  let A := (Smoothing.absorption hf ha).2
  let B := shield_classical (add_pos hs hh) (1/2) (1/2) C 0
  let D := shield_classical (add_pos hs hk.1) (p a) (3/8) (wall a) R
  have posB (r) (hr : s ≤ r) (y) := shield_nn hc (add_pos (hs.trans_le hr) hh) (1/2) (1/2) 0 y
  have posD (r) (hr : s ≤ r) (y) :=
    shield_nn (wall_pos ha).le (add_pos (hs.trans_le hr) hk.1) (p a) (3/8) R y
  apply sub_le_iff_le_add'.mp
  apply sub_nonpos.mp
  apply exterior (((A.classical hs).sub B).sub D) _ hg _ _ _ ht hx
  · intro T _
    refine ⟨(a-1)^(-p a)*s^(-p a),fun r hr y => ?_⟩
    exact ((sub_le_self _ (posD _ hr.1 y)).trans (sub_le_self _ (posB _ hr.1 y))).trans
      ((hf.universal ha (hs.trans_le hr.1) y).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hs hr.1 (by linarith [one_lt_p ha]))
        (rpow_pos_of_pos (sub_pos.mpr ha.1) _).le))
  · intro y hy
    exact sub_nonpos.mpr ((sub_nonpos.mpr (hi _ hy)).trans (posD _ le_rfl y))
  · intro r hr y hy
    apply sub_nonpos.mpr
    apply (sub_le_self _ (posB r hr y)).trans
    have hu := hs.trans_le hr
    apply (hf.constant_bound ha h₀ hC hu y).trans
    apply (shifted_cap ha hk hu.le).trans
    simp only [shield,hb y hy,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_div,exp_zero,mul_one]
    exact mul_le_mul_of_nonneg_right (wall_base ha) (rpow_pos_of_pos (add_pos hu hk.1) _).le
  intro r hr y _ hp
  have ht' := hs.trans hr
  have hu : 0 ≤ B.residual r y + D.residual r y +
      (shield (1/2) (1/2) h C 0 r y + shield (p a) (3/8) k (wall a) R r y)^a :=
    shifted_sum ha (add_pos hs hk.1) (add_pos ht' hk.1) (Or.inr rfl) (add_pos hs hh)
      (add_pos ht' hh) hc
  have hm := rpow_le_rpow (add_nonneg (posB r hr.le y) (posD r hr.le y))
    (lt_sub_iff_add_lt'.mp (sub_pos.mp hp)).le (zero_le_one.trans ha.1.le)
  have h₁ : (A.classical hs).residual r y = -(functionV a f r y ^ a) := by
    rw [A.residual hs,reaction]
  simp only [ClassicalHeat.residual,ClassicalHeat.sub] at h₁ hu ⊢
  linarith only [h₁,hu,hm]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.shifted_exterior

