import StableHeat.Secant.Endpoints

/-! Gaussian tests at their natural scale. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


def test (a h : ℝ) (f : ℝ → ℝ) (y : ℝ) := h^(-p a) * f (y/√h)
def stretch (a R : ℝ) := R^(Lambda a+1/2)

structure Local (a R L h : ℝ) (g : ℝ → ℝ) : Prop where
  hR : 1 ≤ R
  hL : 0 ≤ L
  hh : 0 < h
  hg : Data g
  bound : ∀ x, g x ≤ L*h^(-p a)*exp (-((x/√(R*h))^2))

lemma local_test {R : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hr : 1/b ≤ R)
    (hf : Continuous f) (hL : 0 ≤ L) (he : ∀ x, 0 ≤ f x ∧ f x ≤ L*exp (-b*x^2))
    (hh : 0 < h) : Local a R L h (test a h f) := by
  have hn (x) : 0 ≤ test a h f x := mul_nonneg (rpow_nonneg hh.le _) (he _).1
  have h₁ (x) : test a h f x ≤ L*h^(-p a)*exp (-((x/√(R*h))^2)) := by
    unfold test
    rw [mul_comm L,mul_assoc]
    apply mul_le_mul_of_nonneg_left ((he _).2.trans _) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hL
    have hR' := zero_lt_one.trans_le hR
    rw [exp_le_exp,div_pow,div_pow,sq_sqrt hh.le,sq_sqrt (by positivity),neg_mul,neg_le_neg_iff]
    have hh' := (div_le_iff₀ hb).mp hr
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hh' (sq_nonneg x)]
  refine ⟨hR,hL,hh,⟨BB.of_nonneg (C := L*h^(-p a)) (by unfold test; fun_prop) hn ?_,hn⟩,h₁⟩
  exact fun x => (h₁ x).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))

lemma stretch_pos (a : ℝ) (hR : 0 < C) : 0 < stretch a C := rpow_pos_of_pos hR _
lemma stretch_eq (a : ℝ) (hR : 0 < C) (hh : 0 < h) :
    h^(-p a) = stretch a C * h^ρ a (Lambda a) * amp (Lambda a) (C*h) := by
  rw [stretch,amp,mul_rpow hR.le hh.le,mul_mul_mul_comm,← rpow_add hR,← rpow_add hh,
    add_neg_cancel,rpow_zero,one_mul,show ρ a (Lambda a)+-(Lambda a+1/2) = -p a by
      unfold ρ; ring]

lemma heat_start (l : ℝ) (hs : 0 < s) (x) :
    P s (bell l 1 s) x ≤ wide l s x := by
  have he (y) : bell l 1 s y = √(1/2)/Form.Z*s^(-l)*K (1/2*s) y := by
    simpa using belled l hs (c := 1/2) (by norm_num) y
  have hk : P s (K (1/2*s)) x = K (3/2*s) x := by
    simpa only [sub_zero,show s+1/2*s = 3/2*s by ring] using P_K hs.le (show 0 < 1/2*s by positivity) x 0
  rw [funext he,P_scale,hk,mul_assoc,K_wide _ hs,← mul_assoc]
  apply mul_le_of_le_one_left (bell_pos _ _ hs x).le
  have hz := Form.Z_pos
  field_simp
  exact sqrt_le_sqrt (by norm_num)

namespace Local
variable {R : ℝ} (J : Local a R L h g)
include J

lemma hR' : 0 < R := zero_lt_one.trans_le J.hR
lemma warm (t) (x) : P t g x ≤ L*h^(-p a) := by
  have hL := J.hL
  have hh := J.hh
  simpa only [P_const] using P_mono J.hg.toBB (BB.const (L*h^(-p a))) (fun x =>
    (J.bound x).trans (mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))) t x

lemma spread (x) :
    P (R*h) g x ≤ stretch a R * L * h^ρ a (Lambda a) * wide (Lambda a) (R*h) x := by
  have hR := J.hR'
  have hh := J.hh
  have hL := J.hL
  have hs := mul_pos hR hh
  let B := stretch a R * L * h^ρ a (Lambda a)
  have hB : 0 ≤ B := by unfold B stretch; positivity
  have h₀ (x) : g x ≤ B * bell (Lambda a) 1 (R*h) x := by
    apply (J.bound x).trans
    rw [stretch_eq a hR hh,bell,neg_one_mul]
    unfold B
    exact le_of_eq (by ring)
  have he := P_mono J.hg.toBB ((bell_bb _ zero_le_one hs).scale B) h₀ (R*h) x
  rw [P_scale] at he
  exact he.trans (mul_le_mul_of_nonneg_left (heat_start _ hs _) hB)

end Local
end StableHeat.Mix
