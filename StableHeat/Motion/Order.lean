import StableHeat.Motion.Segment

/-! Comparison with bounded nonnegative killing rates on a closed interval. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


structure RateOn (s T : ℝ) (W : SpaceTime) : Prop where
  nn : ∀ r ∈ Icc s T, ∀ x, 0 ≤ W r x
  bound : ∃ C ≥ 0, ∀ r ∈ Icc s T, ∀ x, W r x ≤ C

lemma RateOn.restrict (h : RateOn s T W) (hs : s ≤ b) (ht : t ≤ T) : RateOn b t W := by
  obtain ⟨C,hC,hb⟩ := h.bound
  have he := Icc_subset_Icc hs ht
  exact ⟨fun _ hr => h.nn _ (he hr),C,hC,fun _ hr => hb _ (he hr)⟩

lemma null_rate (s T) : RateOn s T (fun _ _ => 0) :=
  ⟨fun _ _ _ => le_rfl,0,le_rfl,fun _ _ _ => le_rfl⟩

namespace Segment

lemma improve (h : Segment s T u F) (hst : s ≤ t) (ht : t ≤ T)
    (h0 : ∀ y, u s y ≤ 0) (hf : ∀ r ∈ Ioo s t, ∀ y, F r y ≤ c*(b-u r y))
    (x) : b ≤ exp (c*(t-s)) * (b-u t x) := by
  have h₁ : back u t x s ≤ 0 := by
    simpa only [back,P_const] using P_mono (h.bb s ⟨le_rfl,hst.trans ht⟩) (BB.const 0) h0 (t-s) x
  have h₂ (r) (hr : r ∈ Ioo s t) : back F t x r ≤ c*(b-back u t x r) := by
    have hp : r ∈ Icc s T := ⟨hr.1.le,hr.2.le.trans ht⟩
    have he := P_mono (h.source _ hp) (((BB.const b).sub (h.bb _ hp)).scale c)
      (hf r hr) (t-r) x
    rwa [P_scale,P_sub (BB.const _) (h.bb _ hp),P_const] at he
  simpa only [back,sub_self,P_zero] using Trajectory.scalar hst (h.ac le_rfl hst ht x)
    (h.diff le_rfl hst ht x) h₂ h₁

theorem nonpositive (h : Segment s T u F) (hst : s ≤ T) (hc : 0 ≤ c)
    (h0 : ∀ y, u s y ≤ 0)
    (hf : ∀ r ∈ Icc s T, ∀ y, ∀ b ≥ 0, u r y ≤ b → F r y ≤ c*(b-u r y))
    (x) : u T x ≤ 0 := by
  obtain ⟨B,hB,hb⟩ := h.bound
  let d := 1 - (exp (c*(T-s)))⁻¹
  have hd : 0 ≤ d :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀
      (one_le_exp_iff.mpr (mul_nonneg hc (sub_nonneg.mpr hst))))
  have hd1 : d < 1 := sub_lt_self _ (inv_pos.mpr (exp_pos _))
  have he (n : ℕ) : ∀ t ∈ Icc s T, ∀ y, u t y ≤ d^n * B := by
    induction n with
    | zero =>
      intro t ht y
      simpa using (le_abs_self _).trans (hb t ht y)
    | succ n ih =>
      intro t ht y
      have hbn := mul_nonneg (pow_nonneg hd n) hB
      have hu := h.improve (c := c) ht.1 ht.2 h0 (b := d^n * B) (fun r hr z =>
        hf r ⟨hr.1.le,hr.2.le.trans ht.2⟩ z _ hbn
          (ih _ ⟨hr.1.le,hr.2.le.trans ht.2⟩ z)) y
      have hle := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ht.2 s) hc)) (sub_nonneg.mpr (ih _ ht y))
      have hh := hu.trans hle
      rw [← div_le_iff₀' (exp_pos _)] at hh
      rw [pow_succ',mul_assoc d]
      unfold d
      rw [sub_mul, one_mul,inv_mul_eq_div]
      linarith
  have hl := ge_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_lt_one hd hd1).mul_const B)
    (.of_forall fun n => he n T (right_mem_Icc.mpr hst) x)
  simpa only [zero_mul] using hl

lemma negative (h : Segment s T u F) (hst : s ≤ T) (hw : RateOn s T W)
    (h₀ : ∀ y, u s y ≤ 0)
    (he : ∀ r ∈ Icc s T, ∀ y, F r y ≤ -(W r y * u r y)) (x) : u T x ≤ 0 := by
  obtain ⟨C,hC,hb⟩ := hw.bound
  apply h.nonpositive hst hC h₀ _ x
  intro r hr y b hh hy
  linarith only [he r hr y,mul_nonneg (hw.nn r hr y) hh,
    mul_nonneg (sub_nonneg.mpr (hb r hr y)) (sub_nonneg.mpr hy)]

lemma compare (h : Segment s T u F) (k : Segment s T v G)
    (hst : s ≤ T) (hw : RateOn s T W) (h₀ : ∀ y, u s y ≤ v s y)
    (h₁ : ∀ r ∈ Icc s T, ∀ y, F r y ≤ -(W r y * u r y))
    (h₂ : ∀ r ∈ Icc s T, ∀ y, -(W r y * v r y) ≤ G r y) (x) : u T x ≤ v T x := by
  apply sub_nonpos.mp
  refine (h.sub k).negative hst hw (fun y => sub_nonpos.mpr (h₀ y)) ?_ x
  intro r hr y
  rw [mul_sub]
  linarith only [h₁ r hr y,h₂ r hr y]

end Segment
end StableHeat.Mix

