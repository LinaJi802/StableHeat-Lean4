import StableHeat.Bands.Moments

/-! A band of the sum is covered by two adjacent bands for each summand.
No independence of the summands is used. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f g : Ω → ℝ} {d b Q s C K D : ℝ}

def logCost (D : ℝ) := (1+log 2)^D
lemma logCost_pos (D) : 0 < logCost D := rpow_pos_of_pos
  (add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg (by norm_num))) _

omit [MeasurableSpace Ω] in
lemma cover (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (t) :
    band (fun w => f w + g w) t ⊆ (band f t ∪ band f (t/2)) ∪ (band g t ∪ band g (t/2)) := by
  have key {k : Ω → ℝ} (w : Ω) (hw : k w ≤ t) (hl : t/2/2 < k w) :
      w ∈ band k t ∪ band k (t/2) := by
    rcases le_or_gt (k w) (t/2) with hr|hr
    · exact .inr ⟨hl,hr⟩
    · exact .inl ⟨hr,hw⟩
  intro w hw
  change f w + g w ∈ Ioc (t/2) t at hw
  rcases lt_or_ge (t/2/2) (f w) with h|h
  · exact .inl (key w (by linarith [hw.2,hg w]) h)
  · exact .inr (key w (by linarith [hw.2,hf w]) (by linarith [hw.1]))

omit [IsFiniteMeasure μ] in
lemma Windows.half_below (hw : Windows μ f s Q D C) (hd : 0 ≤ D)
    (hC : 0 ≤ C) {t : ℝ} (ht : t ∈ Ioc 0 s) :
    μ.real (band f (t/2)) ≤ C*logCost D*s^Q*(1+log (s/t))^D := by
  have hs := ht.1.trans_le ht.2
  have hp := ht.1
  have hl : 0 ≤ log (s/t) := log_nonneg ((one_le_div hp).mpr ht.2)
  refine (hw.small _ ⟨half_pos hp,by linarith [ht.2]⟩).trans ?_
  have he : 1+log (s/(t/2)) ≤ (1+log 2)*(1+log (s/t)) := by
    rw [show s/(t/2) = 2*(s/t) by ring,log_mul (by norm_num) (by positivity)]
    linarith [mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hl]
  have hh := rpow_le_rpow (add_nonneg zero_le_one (log_nonneg
    ((one_le_div (half_pos hp)).mpr (by linarith [ht.2])))) he hd
  rw [mul_rpow (add_nonneg zero_le_one (log_nonneg (by norm_num))) (by positivity)] at hh
  unfold logCost
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*s^Q)).trans_eq (by ring)

omit [IsFiniteMeasure μ] in
lemma Windows.half_above (hw : Windows μ f s Q D C) (hd : 0 ≤ D) (hs : 0 < s) (hq : 0 ≤ Q)
    (hC : 0 ≤ C) {t : ℝ} (ht : s ≤ t) :
    μ.real (band f (t/2)) ≤ C*logCost D*t^Q := by
  have hp := hs.trans_le ht
  rcases le_total s (t/2) with hh|hh
  · refine (hw.big _ hh).trans (mul_le_mul ?_
      (rpow_le_rpow (half_pos hp).le (by linarith) hq) (by positivity)
      (mul_nonneg hC (logCost_pos D).le))
    exact le_mul_of_one_le_right hC (one_le_rpow
      (le_add_of_nonneg_right (log_nonneg (by norm_num))) hd)
  · refine (hw.small _ ⟨half_pos hp,hh⟩).trans ?_
    have hl : log (s/(t/2)) ≤ log 2 := log_le_log (by positivity)
      ((div_le_iff₀ (half_pos hp)).mpr (by linarith))
    have hn := log_nonneg ((one_le_div (half_pos hp)).mpr hh)
    rw [mul_right_comm C (logCost D)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hs.le ht hq) hC)
      (rpow_le_rpow (by positivity) (add_le_add le_rfl hl) hd) (by positivity) (by positivity)

lemma Windows.add (hw : Windows μ f s Q D C) (hw' : Windows μ g s Q D K)
    (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w) (hd : 0 ≤ D) (hs : 0 < s) (hq : 0 ≤ Q)
    (hC : 0 ≤ C) (hK : 0 ≤ K) :
    Windows μ (fun w => f w + g w) s Q D ((C+K)*(1+logCost D)) := by
  have h (t) : μ.real (band (fun w => f w + g w) t) ≤
      (μ.real (band f t)+μ.real (band f (t/2))) + (μ.real (band g t)+μ.real (band g (t/2))) :=
    (measureReal_mono (cover hf hg t)).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  refine ⟨hw.meas.add hw'.meas,fun t ht => (h t).trans ?_,fun t ht => (h t).trans ?_⟩
  · exact (add_le_add (add_le_add (hw.big t ht) (hw.half_above hd hs hq hC ht))
      (add_le_add (hw'.big t ht) (hw'.half_above hd hs hq hK ht))).trans_eq (by ring)
  · exact (add_le_add (add_le_add (hw.small t ht) (hw.half_below hd hC ht))
      (add_le_add (hw'.small t ht) (hw'.half_below hd hK ht))).trans_eq (by ring)

end StableHeat.Bands
