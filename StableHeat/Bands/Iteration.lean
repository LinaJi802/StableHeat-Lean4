import StableHeat.Rates

/-! A dyadic summation estimate in both directions. The remainder at
the open endpoint is bounded by a geometric sequence. -/
noncomputable section
namespace StableHeat.Bands
open Real Filter Topology Set
variable {c d b C e U r : ℝ}

def factor (c d : ℝ) := (1 - c^d)⁻¹
lemma factor_pos (h : c^d < 1) : 0 < factor c d := inv_pos.mpr (sub_pos.mpr h)

lemma iteration (hc : 0 < c) (hb : 0 < b) (hC : 0 ≤ C) (hd : c^d < 1)
    (he : c^e < 1) {f : ℝ → ℝ}
    (hh : ∀ n : ℕ, f (c^n*b) ≤ U*(c^n*b)^e)
    (hs : ∀ n : ℕ, f (c^n*b) ≤ f (c*(c^n*b))+C*(c^n*b)^d) :
    f b ≤ factor c d*C*b^d := by
  let K := factor c d*C
  have hk : 0 ≤ K := mul_nonneg (factor_pos hd).le hC
  have hk' : K - K*c^d = C := by
    have h : 1-c^d ≠ 0 := (sub_pos.mpr hd).ne'
    unfold K factor
    field_simp
  have h (n : ℕ) : f b - K*b^d ≤ f (c^n*b) - K*(c^n*b)^d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc c (c^n) b, mul_rpow hc.le (show 0 ≤ c^n*b by positivity)]
      refine ih.trans ?_
      linarith only [hs n,congrArg (· * (c^n*b)^d) hk']
  have hl : Tendsto (fun n : ℕ => U*(c^n*b)^e) atTop (𝓝 0) := by
    have hh' := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (rpow_nonneg hc.le _) he).mul_const (b^e)).const_mul U
    simp only [zero_mul,mul_zero] at hh'
    refine hh'.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [mul_rpow (pow_nonneg hc.le _) hb.le,← rpow_natCast_mul hc.le,mul_comm (n:ℝ),
      rpow_mul_natCast hc.le]
  apply sub_nonpos.mp
  exact ge_of_tendsto' hl fun n => (h n).trans
    ((sub_le_self _ (mul_nonneg hk (rpow_nonneg (by positivity) _))).trans (hh n))

lemma low_iteration (hb : 0 < b) (hC : 0 ≤ C) (hd : 0 < d) (he : 0 < e) {f : ℝ → ℝ}
    (hh : ∀ t ∈ Ioc (0:ℝ) b, f t ≤ U*t^e)
    (hs : ∀ t ∈ Ioc (0:ℝ) b, f t ≤ f (t/2)+C*t^d) :
    f b ≤ factor (1/2) d*C*b^d := by
  have hit (n : ℕ) : (1/2:ℝ)^n*b ∈ Ioc 0 b := ⟨by positivity,
    mul_le_of_le_one_left hb.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  apply iteration (by norm_num) hb hC (rpow_lt_one (by norm_num) (by norm_num) hd)
    (rpow_lt_one (by norm_num) (by norm_num) he) (fun n => hh _ (hit n))
  intro n
  simpa only [one_div,div_eq_inv_mul,mul_one] using hs _ (hit n)

lemma high_iteration (hb : 0 < b) (hC : 0 ≤ C) (hd : d < 0) (he : e < 0) {f : ℝ → ℝ}
    (hh : ∀ t ≥ b, f t ≤ U*t^e)
    (hs : ∀ t ≥ b, f t ≤ f (2*t)+C*t^d) :
    f b ≤ factor 2 d*C*b^d := by
  have hit (n : ℕ) : b ≤ (2:ℝ)^n*b := le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
  exact iteration (by norm_num) hb hC (rpow_lt_one_of_one_lt_of_neg (by norm_num) hd)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) he) (fun n => hh _ (hit n))
    (fun n => hs _ (hit n))

lemma log_power (hd : 0 < d) (he : 0 < e) :
    ∃ K > 0, ∀ t ≥ (1:ℝ), (1+log t)^d ≤ K*t^e := by
  let k := e/d
  have hk : 0 < k := div_pos he hd
  refine ⟨(1+k⁻¹)^d,by positivity,fun t ht => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have hl : 1 + log t ≤ (1+k⁻¹) * t^k := by
    rw [add_mul,one_mul,← div_eq_inv_mul]
    exact add_le_add (one_le_rpow ht hk.le) (log_le_rpow_div hp.le hk)
  refine (rpow_le_rpow (add_nonneg zero_le_one (log_nonneg ht)) hl hd.le).trans_eq ?_
  rw [mul_rpow (by positivity) (rpow_nonneg hp.le _),← rpow_mul hp.le,
    show k*d=e from div_mul_cancel₀ _ hd.ne']

end StableHeat.Bands
