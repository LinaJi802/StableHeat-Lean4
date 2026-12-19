import StableHeat.Heat.Trajectory

/-! Comparison of trajectories on arbitrary finite positive time strips. -/
noncomputable section
namespace StableHeat.Heat.Trajectory
open Set Real MeasureTheory Filter Topology
variable {u v F G W : SpaceTime} {a c b s t T : ℝ}

lemma scalar {f g : ℝ → ℝ} (hst : s ≤ t)
    (hf : AbsolutelyContinuousOnInterval f s t)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t), HasDerivAt f (g r) r)
    (h : ∀ r ∈ Ioo s t, g r ≤ c*(b-f r)) (hs : f s ≤ 0) :
    b ≤ exp (c*(t-s)) * (b-f t) := by
  let A := fun r => exp (c*(r-s))
  have da (r) : HasDerivAt A (A r * c) r := by
    simpa only [A, mul_one] using (((hasDerivAt_id' r).sub_const s).const_mul c).exp
  have ca : ContDiff ℝ 1 A := by unfold A; fun_prop
  have hc : AbsolutelyContinuousOnInterval (fun _ => b) s t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have ha : AbsolutelyContinuousOnInterval (fun y => A y * (b-f y)) s t :=
    ca.contDiffOn.absolutelyContinuousOnInterval.fun_mul (hc.sub hf)
  have hn : 0 ≤ ∫ r in s..t, deriv (fun y => A y * (b-f y)) r := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with r hr hmem
    have d : deriv (fun y => A y * (b-f y)) r = A r * c * (b-f r) + A r * -g r :=
      ((da r).mul (hr.const_sub b)).deriv
    rw [d]
    have hp : 0 < A r := exp_pos _
    change 0 ≤ _
    linarith [mul_le_mul_of_nonneg_left (h r hmem) hp.le]
  rw [ha.integral_deriv_eq_sub] at hn
  have eq : A s = 1 := by simp [A]
  rw [eq,one_mul] at hn
  change b ≤ A t * (b-f t)
  linarith

lemma improve (h : Trajectory u F) (hs : 0 < s) (hst : s ≤ t)
    (h0 : ∀ y, u s y ≤ 0) (hf : ∀ r ∈ Ioo s t, ∀ y, F r y ≤ c*(b-u r y))
    (x) : b ≤ exp (c*(t-s)) * (b-u t x) := by
  have h₁ : back u t x s ≤ 0 := by
    simpa only [back,P_const] using P_mono (h.bb s hs) (BB.const 0) h0 (t-s) x
  have h₂ (r) (hr : r ∈ Ioo s t) : back F t x r ≤ c*(b-back u t x r) := by
    have hp := hs.trans hr.1
    have he := P_mono (h.source _ hp) (((BB.const b).sub (h.bb _ hp)).scale c)
      (hf r hr) (t-r) x
    rwa [P_scale,P_sub (BB.const _) (h.bb _ hp),P_const] at he
  simpa only [back,sub_self,P_zero] using scalar hst (h.ac hs hst x) (h.diff hs hst x) h₂ h₁

theorem nonpositive (h : Trajectory u F) (hs : 0 < s) (hst : s ≤ T) (hc : 0 ≤ c)
    (h0 : ∀ y, u s y ≤ 0)
    (hf : ∀ r ∈ Icc s T, ∀ y, ∀ b ≥ 0, u r y ≤ b → F r y ≤ c*(b-u r y))
    (x) : u T x ≤ 0 := by
  obtain ⟨B,hB,hb⟩ := h.bound s T hs hst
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
      have hu := h.improve (c := c) hs ht.1 h0 (b := d^n * B) (fun r hr z =>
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

theorem linear (h : Trajectory u F) (k' : Trajectory v G)
    (hs : 0 < s) (hst : s ≤ t) (hc : 0 ≤ c) (h₀ : ∀ y, u s y ≤ v s y)
    (hw : ∀ r ∈ Icc s t, ∀ y, W r y ∈ Icc (0:ℝ) c)
    (h₁ : ∀ r ∈ Icc s t, ∀ y, F r y ≤ -(W r y * u r y))
    (h₂ : ∀ r ∈ Icc s t, ∀ y, -(W r y * v r y) ≤ G r y) (x) : u t x ≤ v t x := by
  apply sub_nonpos.mp
  apply (h.sub k').nonpositive hs hst hc (fun y => sub_nonpos.mpr (h₀ y)) _ x
  intro r hr y b hb hy
  obtain ⟨hp,hc'⟩ := hw r hr y
  linarith [h₁ r hr y,h₂ r hr y,mul_nonneg hp hb,
    mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hy)]

theorem nonlinear (h : Trajectory u (reaction a u)) (k' : Trajectory v (reaction a v))
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (hst : s ≤ t)
    (hn : ∀ r > 0, ∀ y, 0 ≤ u r y) (hm : ∀ r > 0, ∀ y, 0 ≤ v r y)
    (h₀ : ∀ y, u s y ≤ v s y) (x) : u t x ≤ v t x := by
  obtain ⟨C,hC,hb⟩ := k'.bound s t hs hst
  have ha' := zero_lt_one.trans ha.1
  let c := a*C^(a-1)
  have hc : 0 ≤ c := mul_nonneg ha'.le (rpow_nonneg hC _)
  apply sub_nonpos.mp
  apply (h.sub k').nonpositive hs hst hc (fun y => sub_nonpos.mpr (h₀ y)) _ x
  intro r hr y b hb' hy
  have hu := hn _ (hs.trans_le hr.1) y
  have hv := hm _ (hs.trans_le hr.1) y
  unfold reaction
  rcases le_total (v r y) (u r y) with hle|hle
  · linarith [rpow_le_rpow hv hle ha'.le,mul_nonneg hc (sub_nonneg.mpr hy)]
  · have hh : a * (v r y)^(a-1) ≤ c := mul_le_mul_of_nonneg_left (rpow_le_rpow hv
      ((le_abs_self _).trans (hb _ hr y)) (sub_nonneg.mpr ha.1.le)) ha'.le
    linarith [pow_mono_residual ha.1 hu hle hh,mul_nonneg hc hb']

end StableHeat.Heat.Trajectory
