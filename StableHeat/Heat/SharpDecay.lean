import StableHeat.Heat.FirstDecay

/-!
# Sharp decay without assuming a semigroup expansion

A scalar integrating factor absorbs the preliminary error in the killing
rate. Its total logarithmic increase is finite.
-/
noncomputable section
namespace StableHeat.Profile
open Set Real MeasureTheory Filter Topology Heat Shooting
variable {a t l : ℝ} (P : Profile a)

def kill (a t x : ℝ) := a * pointV a 1 t x ^ (a-1)

lemma gap_kill (he : Function.Even P.F) (ht : 0 < t) (x) :
    P.changeGap t x ≤ -(kill a t x * P.gap t x) := by
  have h := slope_convex P.range_a.1 ((point_mild P.range_a zero_le_one).nn _ ht x)
    (P.dominates he zero_le_one ht x)
  unfold changeGap kill reaction gap
  linarith

lemma kill_bounds (he : Function.Even P.F) (ht : 1 ≤ t) (x) :
    kill a t x ∈ Icc (0:ℝ) (P.W 0) := by
  have hp := zero_lt_one.trans_le ht
  have hu := (point_mild P.range_a zero_le_one).nn _ hp x
  have ha := zero_lt_one.trans P.range_a.1
  refine ⟨mul_nonneg ha.le (rpow_nonneg hu _),?_⟩
  have h := mul_le_mul_of_nonneg_left (rpow_le_rpow hu (P.dominates he zero_le_one hp x)
    (sub_nonneg.mpr P.range_a.1.le)) ha.le
  apply h.trans
  rw [P.self_power hp,← mul_div_assoc,← Profile.W]
  exact (div_le_self (P.W_pos _).le ht).trans
    ((le_abs_self _).trans ((Form.profile_bounded P he).bound _))

lemma error_bound (he : Function.Even P.F) :
    ∃ r > 0, ∃ C > 0, ∀ t ≥ 1, ∀ x,
      P.W (x/√t)/t - kill a t x ≤ C*r*t^(-r-1) := by
  obtain ⟨R,hR,B,hB,hb⟩ := P.preliminary_decay he
  have ha := zero_lt_one.trans P.range_a.1
  have η := sub_pos.mpr P.range_a.1
  let r := R*(a-1)
  have hr := mul_pos hR η
  refine ⟨r,hr,a*B^(a-1)/r,div_pos (mul_pos ha (rpow_pos_of_pos hB _)) hr,
    fun t ht x => ?_⟩
  have hp := zero_lt_one.trans_le ht
  have hu := (point_mild P.range_a zero_le_one).nn _ hp x
  have h := (diff_power P.range_a hu (P.dominates he zero_le_one hp x)).trans
    (rpow_le_rpow (P.gap_nn he hp x) (hb _ ht x) η.le)
  rw [P.self_power hp,mul_rpow hB.le (rpow_nonneg hp.le _),← rpow_mul hp.le,
    show (-p a-R)*(a-1) = -r-1 by unfold r; linarith [p_mul P.range_a.1]] at h
  rw [div_mul_cancel₀ _ (show r ≠ 0 from hr.ne'),W,kill,mul_div_assoc,← mul_sub,mul_assoc a
    (B^(a-1))]
  exact mul_le_mul_of_nonneg_left h ha.le

lemma W_sub_anti : AntitoneOn (fun z => P.W z - P.w z) (Ici 0) := by
  intro x hx y hy hxy
  simp only [W,← sub_one_mul]
  exact mul_le_mul_of_nonneg_left (P.w_anti hx hy hxy) (sub_nonneg.mpr P.range_a.1.le)

lemma sharp_comparison (he : Function.Even P.F) (G : Ground P.W l) :
    ∃ D > 0, ∀ t ≥ 1, ∀ x, P.gap t x ≤ D * t^(-(l+1/2))*G.H (x/√t) := by
  obtain ⟨r,hr,C,hC,h⟩ := P.error_bound he
  let B := fun t x => P.F 0*t^(-(l+1/2))*exp (C*(1-t^(-r))) * G.H (x/√t)
  have hs := G.H_stationary (Form.profile_bounded P he) (P.W_even he)
  have hb (t) (ht : 1 ≤ t) (x) : P.gap t x ≤ B t x := by
    apply (P.gap_traj he).linear (hs.boosted (P.F 0) C r) (W := kill a)
      zero_lt_one ht (P.W_pos 0).le ?_ (fun _ hu => P.kill_bounds he hu.1)
      (fun _ hu y => P.gap_kill he (zero_lt_one.trans_le hu.1) y) ?_ x
    · intro y
      simpa using (P.gap_zero y).trans (G.dominates_profile P he P.W_sub_anti y)
    · intro s hu y
      have hp := zero_lt_one.trans_le hu.1
      have hn : 0 ≤ B s y :=
        (mul_pos (mul_pos (mul_pos (P.pos _) (rpow_pos_of_pos hp _)) (exp_pos _)) (G.H_pos _)).le
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [h _ hu.1 y]) hn
  refine ⟨P.F 0*exp C,mul_pos (P.pos _) (exp_pos _),fun t ht x => (hb t ht x).trans ?_⟩
  have hp := zero_lt_one.trans_le ht
  have ee := exp_le_exp.mpr (show C*(1-t^(-r)) ≤ C by
    linarith [mul_pos hC (rpow_pos_of_pos hp (-r))])
  unfold B
  rw [mul_right_comm (P.F 0) (exp C)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ee
    (mul_pos (P.pos _) (rpow_pos_of_pos hp _)).le) (G.H_pos _).le

theorem sharp_decay (he : Function.Even P.F) (G : Ground P.W l) {d : ℝ} (hd : d < 1/2) :
    ∃ C > 0, ∀ t ≥ 1, ∀ x, P.gap t x ≤ C * t^(-(l+1/2))*exp (-d*(x/√t)^2) := by
  obtain ⟨D,hD,h⟩ := P.sharp_comparison he G
  obtain ⟨B,hB,hb⟩ := G.gaussian (d := max d (1/3))
    (lt_max_of_lt_right (by norm_num)) (max_lt hd (by norm_num))
  refine ⟨D*B,mul_pos hD hB,fun t ht x => (h t ht x).trans ?_⟩
  have hp := zero_lt_one.trans_le ht
  have e : G.H (x/√t) ≤ B * exp (-d * (x/√t)^2) := (hb _).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left _ _)) (sq_nonneg _))) hB.le)
  apply (mul_le_mul_of_nonneg_left e (mul_pos hD (rpow_pos_of_pos hp (-(l+1/2)))).le).trans_eq
  ring

end StableHeat.Profile
