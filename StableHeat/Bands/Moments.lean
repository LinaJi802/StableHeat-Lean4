import StableHeat.Bands.Truncate

/-! Summing the small and large windows of one random variable. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Ω → ℝ} {d b Q s C K D : ℝ}

structure Windows (μ : Measure Ω) (f : Ω → ℝ) (s Q D C : ℝ) : Prop where
  meas : Measurable f
  big : ∀ t ≥ s, μ.real (band f t) ≤ C*t^Q
  small : ∀ t ∈ Ioc 0 s, μ.real (band f t) ≤ C*s^Q*(1+log (s/t))^D

omit [IsFiniteMeasure μ] in
lemma Windows.below (hw : Windows μ f s Q D C) (hs : 0 < s) (hQ : 0 ≤ Q)
    (hC : 0 ≤ C) (hk : 1 ≤ K) (hd : 0 < d)
    (hl : ∀ t ≥ (1:ℝ), (1+log t)^D ≤ K*t^(d/2))
    (hb : s ≤ b) {t : ℝ} (ht : t ∈ Ioc 0 b) :
    μ.real (band f t) * t^d ≤ C*K*b^(Q+d/2)*t^(d/2) := by
  have h := ht.1
  have hp := hs.trans_le hb
  have hc : 0 ≤ K := zero_le_one.trans hk
  have he : μ.real (band f t) ≤ C*b^Q*(K*(b/t)^(d/2)) := by
    rcases le_total s t with h₁|h₁
    · refine (hw.big _ h₁).trans ?_
      exact (mul_le_mul_of_nonneg_left (rpow_le_rpow h.le ht.2 hQ) hC).trans
        (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hk
          (one_le_rpow ((one_le_div h).mpr ht.2) (by positivity))))
    · refine (hw.small _ ⟨h,h₁⟩).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hs.le hb hQ) hC)
        ((hl _ ((one_le_div h).mpr h₁)).trans
          (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right hb h.le) (by positivity)) hc))
        (rpow_nonneg (add_nonneg zero_le_one (log_nonneg ((one_le_div h).mpr h₁))) _)
        (by positivity)
  refine (mul_le_mul_of_nonneg_right he (rpow_nonneg h.le _)).trans_eq ?_
  rw [div_rpow hp.le h.le,rpow_add hp,
    show t^d = t^(d/2)*t^(d/2) by rw [← rpow_add h,add_halves]]
  have ht' := rpow_pos_of_pos h (d/2)
  field_simp

lemma Windows.low_bound (hw : Windows μ f s Q D C) (hs : 0 < s) (hQ : 0 ≤ Q)
    (hC : 0 ≤ C) (hk : 1 ≤ K) (hd : 0 < d)
    (hl : ∀ t ≥ (1:ℝ), (1+log t)^D ≤ K*t^(d/2)) (hb : s ≤ b) :
    (∫ w, low d b (f w) ∂μ) ≤ factor (1/2) (d/2)*C*K*b^(d+Q) := by
  have hp := hs.trans_le hb
  have hc : 0 ≤ K := zero_le_one.trans hk
  let L (t) := ∫ w, low d t (f w) ∂μ
  have hu (t) (ht : t ∈ Ioc 0 b) : L t ≤ μ.real univ * t^d := by
    rw [← smul_eq_mul,← integral_const]
    exact integral_mono (low_int hw.meas hd.le ht.1.le) (integrable_const _)
      (fun _ => low_le hd.le ht.1.le _)
  have hr (t) (ht : t ∈ Ioc 0 b) : L t ≤ L (t/2)+C*K*b^(Q+d/2)*t^(d/2) :=
    (low_step μ hw.meas hd ht.1).trans
      (add_le_add le_rfl (hw.below hs hQ hC hk hd hl hb ht))
  refine (low_iteration hp (by positivity) (half_pos hd) hd hu hr).trans_eq ?_
  rw [show d+Q = Q+d/2+d/2 by ring,rpow_add hp (Q+d/2) (d/2)]
  ring

lemma Windows.high_bound (hw : Windows μ f s Q D C) (hs : 0 < s)
    (hC : 0 ≤ C) (hd : d < 0) (h : d+Q < 0) (hb : s ≤ b) :
    (∫ w, high d b (f w) ∂μ) ≤ factor 2 (d+Q)*(C*2^Q)*b^(d+Q) := by
  have hp := hs.trans_le hb
  let L (t) := ∫ w, high d t (f w) ∂μ
  have hu (t) (ht : b ≤ t) : L t ≤ μ.real univ * t^d := by
    rw [← smul_eq_mul,← integral_const]
    exact integral_mono (high_int hw.meas hd.le (hp.trans_le ht)) (integrable_const _)
      (fun _ => high_le hd.le (hp.trans_le ht) _)
  refine high_iteration hp (by positivity) h hd hu ?_
  intro t ht
  have ht' := hp.trans_le ht
  refine (high_step μ hw.meas hd ht').trans (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right (hw.big (2*t) (by linarith)) (rpow_nonneg ht'.le _)).trans_eq ?_))
  rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) ht'.le,rpow_add ht']
  ring

end StableHeat.Bands
