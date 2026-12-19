import StableHeat.Motion.Exact

/-! Positive and signed comparisons for the normalized ground-potential equation. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


open Segment

lemma free_upper (h : Sub s t W u) (hst : s ≤ t) (hw : RateOn s t W)
    (hf : Data f) (h₀ : ∀ y, u s y ≤ f y) (x) :
    u t x ≤ P (t-s) f x := by
  apply h.below (free _ _ hf.toBB) hst hw (by simpa using h₀) _ x
  exact fun _ hr y => neg_nonpos.mpr (mul_nonneg (hw.nn _ hr y) (P_nonneg hf.nn _ _))

lemma signed_upper (h : Killed s t W u) (hs : 0 < s) (hst : s ≤ t) (hw : RateOn s t W)
    (hf : Data f) (h₀ : ∀ y, |u s y| ≤ f y) (x) :
    |u t x| ≤ P (t-s) f x := by
  rw [abs_le']
  refine ⟨free_upper h.lower hst hw hf (fun y => (le_abs_self _).trans (h₀ y)) x,?_⟩
  simpa only [neg_one_mul] using free_upper (h.scale hs (-1)).lower hst hw hf
    (fun y => by simpa using (neg_le_abs _).trans (h₀ y)) x

lemma heat_floor (h : Killed s t W u) (hs : 0 < s) (hst : s ≤ t) (hw : RateOn s t W)
    (hC : ∀ r ∈ Icc s t, ∀ y, W r y ≤ C)
    (hf : Data f) (hg : Data g) (h₀ : ∀ y, f y - g y ≤ u s y) (x) :
    exp (-(C*(t-s))) * P (t-s) f x - P (t-s) g x ≤ u t x := by
  let A := fun r => exp (-(C*(r-s)))
  have he : Amplitude A (fun r => -C * A r) := by
    constructor
    · intro r hr
      apply (((((hasDerivAt_id' r).sub_const s).const_mul C).neg).exp).congr_deriv
      unfold A; simp only [Pi.neg_apply]; ring
    · intro r hr
      unfold A; fun_prop
  apply (((free _ _ hf.toBB).multiply hs he).sub (free _ _ hg.toBB)).compare h.seg hst hw
    (by simpa [A] using h₀) _ (fun _ _ _ => le_rfl) x
  intro r hr y
  have hn : 0 ≤ A r := (exp_pos _).le
  have hf' : 0 ≤ heat s f r y := P_nonneg hf.nn _ _
  have hg' : 0 ≤ heat s g r y := P_nonneg hg.nn _ _
  linarith only [mul_le_mul_of_nonneg_right (hC _ hr y) (mul_nonneg hn hf'),
    mul_nonneg (hw.nn _ hr y) hg']

namespace Frame
variable (Q : Frame a)

lemma upper_step (h : Killed s t (potential a) u) (hs : 0 < s) (hst : s ≤ t)
    (hD : 0 ≤ D) (h₀ : ∀ y, u s y ≤ C * Q.H s y + D * wide (Lambda a) s y) (x) :
    u t x ≤ C * Q.H t x + D * P (t-s) (wide (Lambda a) s) x := by
  rw [← sub_le_iff_le_add',← P_scale]
  apply free_upper (h.sub ((Q.eig hs hst).scale hs C)).lower hst (Q.rate hs _)
    ⟨(wide_bb _ hs).scale _,fun y => mul_nonneg hD (bell_pos _ _ hs _).le⟩
  exact fun y => sub_le_iff_le_add'.mpr (h₀ y)

include Q in
lemma upper_all : ∃ B > 0, ∀ {s t : ℝ} {u : SpaceTime}, 0 < s → s ≤ t →
    Killed s t (potential a) u →
    ∀ D ≥ 0, (∀ y, u s y ≤ D * wide (Lambda a) s y) →
    ∀ x, u t x ≤ B * D * wide (Lambda a) t x := by
  let M := 2^Lambda a * √(3/2)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨K,hK,hk⟩ := Q.drift
  have hA := Q.a_pos
  have hi (n : ℕ) {s t : ℝ} {u : SpaceTime} (hs : 0 < s) (hst : s ≤ t)
      (he : Killed s t (potential a) u) (h : t ≤ 2^n*s)
      (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
      (h₀ : ∀ y, u s y ≤ C*Q.H s y + D*wide (Lambda a) s y) (x) :
      u t x ≤ ((C+2*K*D)*Q.A + M*D) * wide (Lambda a) t x := by
    induction n generalizing s C D <;> by_cases hle : t ≤ 2*s
    all_goals try
        apply (Q.upper_step he hs hst hD h₀ x).trans
        have ht := hs.trans_le hst
        have hl := mul_le_mul_of_nonneg_left (Q.H_wide ht x) hC
        have hm := mul_le_mul_of_nonneg_left (heat_wide Q.lam.le hs hst hle x) hD
        have hw : 0 ≤ wide (Lambda a) t x := (bell_pos _ _ ht _).le
        unfold M at *
        linarith only [hl,hm,mul_nonneg (mul_nonneg (mul_nonneg hK.le hD) hA.le) hw]
    · simp only [pow_zero,one_mul] at h; linarith
    · rename_i n ih
      have he' := he.restrict le_rfl (le_of_not_ge hle)
      have hx := ih (s := 2*s) (by positivity) (le_of_not_ge hle)
        (he.restrict (by linarith) le_rfl) (by rw [pow_succ,mul_assoc] at h; exact h)
        (C+K*D) (D/8) (by positivity) (by positivity) (fun y => by
          have hl := Q.upper_step he' hs (by linarith) hD h₀ y
          linarith only [hl,mul_le_mul_of_nonneg_left (hk _ hs y) hD])
      refine hx.trans (mul_le_mul_of_nonneg_right ?_ (bell_pos _ _ (hs.trans_le hst) _).le)
      linarith only [mul_nonneg (mul_nonneg hK.le hD) hA.le,mul_nonneg hM.le hD]
  refine ⟨2*K*Q.A+M,by positivity,?_⟩
  intro s t u hs hst he D hD h₀ x
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (t/s) (show (1:ℝ) < 2 by norm_num)
  apply (hi n hs hst he ((div_lt_iff₀ hs).mp hn).le 0 D le_rfl hD
    (fun y => by simpa using h₀ y) x).trans
  exact le_of_eq (by ring)

end Frame
end StableHeat.Mix
