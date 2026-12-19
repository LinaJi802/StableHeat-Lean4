import StableHeat.High.Point

/-! Summation of the source below B. The last partial window is
estimated at δ, where the function is bounded by δ. -/
noncomputable section
namespace StableHeat.Jump
open Set Real Filter Topology MeasureTheory SPDE Bands
variable {a t δ w B : ℝ}

lemma dust_ge (ha : 1 < a) (hd : 0 < δ) (hw : δ ≤ w) :
    dust a δ w = δ^a*w^(1-a) := by
  have hp := hd.trans_le hw
  refine min_eq_right ((mul_le_mul_of_nonneg_right
    (rpow_le_rpow hd.le hw (zero_le_one.trans ha.le)) (rpow_nonneg hp.le _)).trans_eq ?_)
  rw [← rpow_add hp,add_sub_cancel,rpow_one]

lemma dust_bound (ha : 1 < a) (hd : 0 < δ) (w) : dust a δ w ≤ δ := by
  rcases le_total w δ with h|h
  · exact (dust_le _ _ _).trans h
  rw [dust_ge ha hd h]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hd h (sub_nonpos.mpr ha.le))
    (rpow_nonneg hd.le _)).trans_eq ?_
  rw [← rpow_add hd,add_sub_cancel,rpow_one]

def trim (a δ t w : ℝ) := if δ ≤ t then below t w (dust a δ w) else 0
lemma trim_nn (a t) (hd : 0 ≤ δ) (hw : 0 ≤ w) : 0 ≤ trim a δ t w := by
  unfold trim
  split
  · exact below_nn _ _ (dust_nn _ hd hw)
  · exact le_rfl

lemma trim_bound (ha : 1 < a) (hd : 0 < δ) (w) (ht : δ ≤ t) :
    trim a δ t w ≤ δ := by
  rw [trim,ite_eq_left ht,below]
  split
  · exact dust_bound ha hd w
  · exact hd.le

lemma roof (ha : 1 < a) (hd : 0 < δ) (ht : 0 < t) (hw : t/2 ≤ max w δ) :
    dust a δ w ≤ δ^a*(t/2)^(1-a) := by
  rcases le_max_iff.mp hw with h|h
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (half_pos ht) h (sub_nonpos.mpr ha.le)) (rpow_nonneg hd.le _))
  · refine (dust_bound ha hd w).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (half_pos ht) h (sub_nonpos.mpr ha.le))
        (rpow_nonneg hd.le a)))
    rw [← rpow_add hd,add_sub_cancel,rpow_one]

lemma trim_step (ha : 1 < a) (hd : 0 < δ) (hw : 0 ≤ w) (ht : δ ≤ t) {v} (hv : 0 ≤ v) :
    trim a δ t w*v ≤ trim a δ (t/2) w*v + δ^a*(t/2)^(1-a)*below t w v := by
  have hp := hd.trans_le ht
  rw [trim,ite_eq_left ht,below,below]
  split
  next h =>
    rcases le_total (t/2) (max w δ) with hl|hl
    · exact le_add_of_nonneg_of_le (mul_nonneg (trim_nn _ _ hd.le hw) hv)
        (mul_le_mul_of_nonneg_right (roof ha hd hp hl) hv)
    · rw [trim,ite_eq_left (le_max_right _ _ |>.trans hl),below,ite_eq_left
        ((le_max_left _ _).trans hl)]
      exact le_add_of_nonneg_right (by positivity)
  next =>
    rw [zero_mul,mul_zero,add_zero]; exact mul_nonneg (trim_nn _ _ hd.le hw) hv

lemma dust_split (ha : 1 < a) (hd : 0 < δ) (hb : δ ≤ B) (w : ℝ) :
    dust a δ w = trim a δ B w + δ^a*high (1-a) B w := by
  rw [trim,ite_eq_left hb,below,high]
  rcases le_or_gt w B with h|h
  · simp only [ite_eq_left h,ite_eq_right (not_lt.mpr h),mul_zero,add_zero]
  · rw [ite_eq_right h.not_ge,ite_eq_left h,zero_add,dust_ge ha hd (hb.trans h.le)]

variable {S : Type*} [MeasurableSpace S] {f : S → ℝ}
lemma mdust (a δ : ℝ) (hf : Measurable f) : Measurable (fun s => dust a δ (f s)) :=
  by unfold dust; fun_prop
lemma mtrim (a δ t : ℝ) (hf : Measurable f) : Measurable (fun s => trim a δ t (f s)) := by
  by_cases h : δ ≤ t
  · simp only [trim,ite_eq_left h]; exact below_meas hf (mdust _ _ hf) _
  · simp only [trim,ite_eq_right h]; exact measurable_const

end StableHeat.Jump
