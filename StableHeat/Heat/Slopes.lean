import StableHeat.Heat.Barrier

/-! The two lower bounds on the killing rate in the deficit equation. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology
variable {a r x y C : ℝ}

lemma slope_convex (ha : 1 < a) (hx : 0 ≤ x) (hy : x ≤ y) :
    a*x^(a-1)*(y-x) ≤ y^a-x^a := by
  let b := a*x^(a-1)
  have h : Continuous (fun z : ℝ => z^a-b*z) :=
    (continuous_id'.rpow_const (fun _ => .inr (zero_lt_one.trans ha).le)).sub
      (continuous_const.mul continuous_id')
  have he : x^a-b*x ≤ y^a-b*y := by
    apply inc_of_hasDeriv (f := fun z => z^a-b*z) hy h.continuousOn
    intro z hz
    have h₀ := hx.trans_lt hz.1
    have hd := (hasDerivAt_id' z).rpow_const (p := a) (.inl h₀.ne')
    refine ⟨_,hd.sub ((hasDerivAt_id' z).const_mul b),?_⟩
    have hle := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hx hz.1.le (sub_nonneg.mpr ha.le)) (zero_lt_one.trans ha).le
    simpa only [b,mul_one,one_mul,sub_nonneg,mul_comm,mul_left_comm] using hle
  unfold b at he
  linarith

lemma slope_concave (hr : r ∈ Ioo (0:ℝ) 1) (hx : 0 ≤ x) (hy : x ≤ y) (hc : y ≤ C) :
    r*C^(r-1)*(y-x) ≤ y^r-x^r := by
  let b := r*C^(r-1)
  have h : Continuous (fun z : ℝ => z^r-b*z) :=
    (continuous_id'.rpow_const (fun _ => .inr hr.1.le)).sub (continuous_const.mul continuous_id')
  have he : x^r-b*x ≤ y^r-b*y := by
    apply inc_of_hasDeriv (f := fun z => z^r-b*z) hy h.continuousOn
    intro z hz
    have h₀ := hx.trans_lt hz.1
    have hd := (hasDerivAt_id' z).rpow_const (p := r) (.inl h₀.ne')
    refine ⟨_,hd.sub ((hasDerivAt_id' z).const_mul b),?_⟩
    have hle := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos h₀ (hz.2.le.trans hc) (sub_nonpos.mpr hr.2.le)) hr.1.le
    simpa only [b,mul_one,one_mul,sub_nonneg,mul_comm,mul_left_comm] using hle
  unfold b at he
  linarith

lemma rpow_split (ha : 1 < a) (hx : 0 ≤ x) : x^a = x^(a-1)*x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,zero_rpow (zero_lt_one.trans ha).ne',mul_zero]
  · rw [← rpow_add_one h.ne',sub_add_cancel]

lemma slope_improved (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : x ≤ y) (hc : y ≤ C)
    {v : ℝ} (hv : v ≤ x) : (y^(a-1) + (a-1)*C^(a-1-1)*v)*(y-x) ≤ y^a-x^a := by
  have hr : a-1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have he := mul_le_mul_of_nonneg_left (slope_concave hr hx hy hc) hx
  have hp := mul_nonneg hr.1.le (rpow_nonneg (hx.trans (hy.trans hc)) (a-1-1))
  rw [rpow_split ha.1 (hx.trans hy),rpow_split ha.1 hx]
  linarith [mul_nonneg hp (mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hy))]

lemma diff_power (ha : a ∈ Ioo (1:ℝ) 2) (hx : 0 ≤ x) (hy : x ≤ y) :
    y^(a-1) - x^(a-1) ≤ (y-x)^(a-1) := by
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hy) hx
    (sub_nonneg.mpr ha.1.le) (show a-1 ≤ 1 by linarith [ha.2])
  rw [sub_add_cancel] at h
  linarith

/-- Profile-scaled finite solution with original mass one. -/
def finiteProfile (a t z : ℝ) := pointV a (t^γ a) 1 z

lemma finite_nonneg (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (z : ℝ) :
    0 ≤ finiteProfile a r z := (point_mild ha (rpow_nonneg hr.le _)).nn 1 zero_lt_one _

lemma finite_eq (ha : a ∈ Ioo (1:ℝ) 2) (hr : 0 < r) (x : ℝ) :
    pointV a 1 r x = r^(-p a)*finiteProfile a r (x/√r) := by
  simpa only [one_mul,finiteProfile] using point_scaling ha (L := 1) zero_le_one hr x

lemma finite_lower (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ r ≥ 1, ∀ z, B * weight z ≤ finiteProfile a r z := by
  obtain ⟨c,H⟩ := exists_cap ha (Free.of_point (L := 1) zero_le_one)
  refine ⟨Form.Z / E c 1,div_pos Form.Z_pos (E_pos _ _),fun t ht z => ?_⟩
  apply le_trans _ (point_mono ha zero_le_one
    (one_le_rpow ht (gamma_pos ha).le) zero_lt_one z)
  rw [div_mul_eq_mul_div,div_le_iff₀' (E_pos _ _)]
  simpa only [point,K_scale zero_lt_one,sqrt_one,div_one,one_mul] using
    H.lower (point_mild ha zero_le_one) zero_lt_one z

end StableHeat.Heat
