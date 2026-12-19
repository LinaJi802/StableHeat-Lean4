import checks.ExteriorBound

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem normal_kernel (ht : 0 < t+d) (C x : ℝ) :
    shield (1/2) (1/2) d C 0 t x = (C/Form.Z)*Heat.K (t+d) x := by
  rw [shield,Heat.K,sub_zero,rpow_neg ht.le,← Real.sqrt_eq_rpow,
    show -(1/2)*x^2/(t+d)=-(x^2)/(2*(t+d)) by field_simp]
  have hz := Form.Z_pos
  have hr := sqrt_pos_of_pos ht
  field_simp

theorem normalized_exterior (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Continuous g)
    (hs : 0 < s) (hh : 0 < h) (hc : 0 ≤ C)
    (hi : ∀ y, 0 ≤ g y → functionV a f s y ≤ shield (1/2) (1/2) h C 0 s y)
    (hb : ∀ y, g y = 0 → y = R) (ht : s ≤ t) (hx : 0 ≤ g x) :
    functionV a f t x ≤ shield (1/2) (1/2) h C 0 t x +
      shield (p a) (3/8) 0 (wall a) R t x := by
  let A := (Smoothing.absorption hf ha).2
  let B := shield_classical (add_pos hs hh) (1/2) (1/2) C 0
  let D := shield_classical (show 0 < s+0 by simpa) (p a) (3/8) (wall a) R
  have posB (r) (hr : s ≤ r) (y) := shield_nn hc (add_pos (hs.trans_le hr) hh) (1/2) (1/2) 0 y
  have posD (r) (hr : s ≤ r) (y) :=
    shield_nn (wall_pos ha).le (show 0 < r+0 by simpa using hs.trans_le hr) (p a) (3/8) R y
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
    apply (hf.universal ha (hs.trans_le hr) y).trans
    simp only [shield,hb y hy,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_div,exp_zero,mul_one,add_zero]
    exact mul_le_mul_of_nonneg_right (wall_base ha) (rpow_pos_of_pos (hs.trans_le hr) _).le
  intro r hr y _ hp
  have ht' := hs.trans hr
  have hu := (sub_pos.mp hp).trans_le ((sub_le_self _ (posB r hr.le y)).trans
    (hf.universal ha ht' y))
  have h₁ : (A.classical hs).residual r y ≤ 0 := by
    rw [A.residual hs,reaction]
    exact neg_nonpos.mpr (rpow_nonneg ((hf.mild ha).nn _ ht' _) _)
  have h₂ : 0 ≤ B.residual r y := by
    unfold B
    rw [shield_heat]
    ring_nf
    exact le_rfl
  have h₃ : 0 ≤ D.residual r y := wall_free ha hs ht' hu
  simp only [ClassicalHeat.residual,ClassicalHeat.sub] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.normal_kernel
#print axioms StableHeat.Growth.Sampling.normalized_exterior

