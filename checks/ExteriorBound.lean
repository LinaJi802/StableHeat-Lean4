import checks.Exterior
import checks.ExteriorHeat

/-! At a positive contact, the universal absorption bound forces the
Gaussian into the region where its free heat residual is nonnegative. -/
noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


def wall (a : ℝ) := (a-1)^(-p a) * exp (4*p a)

lemma wall_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < wall a :=
  mul_pos (rpow_pos_of_pos (sub_pos.mpr ha.1) _) (exp_pos _)

lemma wall_base (ha : a ∈ Ioo (1:ℝ) 2) : (a-1)^(-p a) ≤ wall a :=
  le_mul_of_one_le_right (rpow_pos_of_pos (sub_pos.mpr ha.1) _).le
    (one_le_exp_iff.mpr (by linarith [one_lt_p ha]))

lemma tail_free (hs : 0 < s) (hh : 0 < h) (hc : 0 ≤ C) (ht : 0 < t) (y) :
    0 ≤ (shield_classical (add_pos hs hh) 0 (1/2) C 0).residual t y := by
  rw [shield_heat]
  refine mul_nonneg (shield_nn hc (add_pos ht hh) _ _ _ _) ?_
  ring_nf
  positivity

lemma wall_free (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (ht : 0 < t)
    (hu : shield (p a) (3/8) 0 (wall a) R t y < (a-1)^(-p a)*t^(-p a)) :
    0 ≤ (shield_classical (show 0 < s+0 by simpa) (p a) (3/8) (wall a) R).residual t y := by
  have hA := rpow_pos_of_pos (sub_pos.mpr ha.1) (-p a)
  have hB := rpow_pos_of_pos ht (-p a)
  have h₁ : 4*p a + -(3/8)*(y-R)^2/t < 0 := by
    apply exp_lt_one_iff.mp
    rw [exp_add]
    unfold shield wall at hu
    rw [add_zero,mul_right_comm _ (exp _),mul_assoc] at hu
    exact lt_of_mul_lt_mul_left (by simpa only [mul_one] using hu :
      (a-1)^(-p a)*t^(-p a) * _ < (a-1)^(-p a)*t^(-p a)*1) (mul_pos hA hB).le
  have h₂ : -(3/8)*(y-R)^2/t < -(4*p a) := by linarith only [h₁]
  rw [shield_heat]
  refine mul_nonneg (shield_nn (wall_pos ha).le (show 0 < t + 0 by simpa) _ _ _ _) ?_
  rw [add_zero]
  have hh := (div_lt_iff₀ ht).mp h₂
  field_simp
  linarith

lemma exterior_diffusion (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hg : Continuous g)
    (hs : 0 < s) (hh : 0 < h) (hc : 0 ≤ C)
    (hi : ∀ y, 0 ≤ g y → functionV a f s y ≤ shield 0 (1/2) h C 0 s y)
    (hb : ∀ y, g y = 0 → y = R) (ht : s ≤ t) (hx : 0 ≤ g x) :
    functionV a f t x ≤ shield 0 (1/2) h C 0 t x +
      shield (p a) (3/8) 0 (wall a) R t x := by
  let A := (Smoothing.absorption hf ha).2
  let B := shield_classical (add_pos hs hh) 0 (1/2) C 0
  let D := shield_classical (show 0 < s+0 by simpa) (p a) (3/8) (wall a) R
  have posB (r) (hr : s ≤ r) (y) := shield_nn hc (add_pos (hs.trans_le hr) hh) 0 (1/2) 0 y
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
  have h₂ : 0 ≤ B.residual r y := tail_free hs hh hc ht' y
  have h₃ : 0 ≤ D.residual r y := wall_free ha hs ht' hu
  simp only [ClassicalHeat.residual,ClassicalHeat.sub] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.exterior_diffusion
