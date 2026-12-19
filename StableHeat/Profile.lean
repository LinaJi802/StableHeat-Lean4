import StableHeat.Calculus

/-!
# Consequences of the point-source profile equation
In this file the profile data are inputs. Existence from the nonlinear heat
equation is separate. We derive the Riccati system, the boundary restrictions at
10, and the strict order of the killing potentials from these data.
-/
noncomputable section
namespace StableHeat
open Set Real Filter Topology

/-- The ODE and Gaussian estimates in (eq:profile). Positivity and the zero
derivative at the origin have been extracted from positivity and evenness. -/
structure Profile (a : ℝ) where
  range_a : a ∈ Ioo (1:ℝ) 2
  F : ℝ → ℝ
  D : ℝ → ℝ
  pos : ∀ x, 0 < F x
  flat : D 0 = 0
  falling : AntitoneOn F (Ici 0)
  dF : ∀ x, HasDerivAt F (D x) x
  ode : ∀ x, HasDerivAt D (2 * F x ^ a - 2 * p a * F x - x * D x) x
  below : ∀ x, γ a ^ p a * exp (-(x^2)/2) ≤ F x
  above : ∀ d : ℝ, 1/4 < d → d < 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ x, F x ≤ C * exp (-d*x^2)

namespace Profile
variable {a b : ℝ} (P : Profile a)

def w (x : ℝ) := P.F x ^ (a-1)
def U (x : ℝ) := x + P.D x / P.F x
def W (x : ℝ) := a * P.w x
def slopeLogW (x : ℝ) := (a-1) * (P.D x / P.F x)

lemma w_pos (x : ℝ) : 0 < P.w x := rpow_pos_of_pos (P.pos x) _
lemma W_pos (x : ℝ) : 0 < P.W x :=
  mul_pos (by linarith [P.range_a.1]) (P.w_pos x)

lemma pow_eq (x : ℝ) : P.F x ^ a = P.w x * P.F x := by
  unfold w
  rw [← rpow_add_one (P.pos x).ne', sub_add_cancel]

lemma dw (x : ℝ) : HasDerivAt P.w ((a-1) * (P.U x - x) * P.w x) x := by
  have h := P.pos x
  refine ((P.dF x).rpow_const (p := a-1) (.inl h.ne')).congr_deriv ?_
  unfold U w
  rw [rpow_sub_one h.ne']
  field_simp
  ring

lemma dRatio (x : ℝ) :
    HasDerivAt (fun z => P.D z / P.F z)
      (2*P.w x - 2*p a - x*(P.D x/P.F x) - (P.D x/P.F x)^2) x := by
  have h := P.pos x
  refine ((P.ode x).div (P.dF x) h.ne').congr_deriv ?_
  rw [P.pow_eq x]
  field_simp

lemma dU (x : ℝ) :
    HasDerivAt P.U (1 - 2/(a-1) + 2 * P.w x + (x - P.U x) * P.U x) x := by
  refine ((hasDerivAt_id' x).add (P.dRatio x)).congr_deriv ?_
  unfold U p
  ring

@[simp] lemma U_zero : P.U 0 = 0 := by simp [U, P.flat]

lemma dlogW (x : ℝ) : HasDerivAt (fun y => log (P.W y)) (P.slopeLogW x) x := by
  have ha : 0 < a := by linarith [P.range_a.1]
  have hw := P.w_pos x
  have hf := P.pos x
  refine (((P.dw x).const_mul a).log (P.W_pos x).ne').congr_deriv ?_
  unfold slopeLogW U
  field_simp
  ring

lemma dslopeLogW (x : ℝ) :
    HasDerivAt P.slopeLogW
      (-x * P.slopeLogW x - P.slopeLogW x ^ 2 / (a-1) - 2 +
        2 * ((a-1)/a) * P.W x) x := by
  have h := sub_pos.mpr P.range_a.1
  have ha : 0 < a := by linarith
  have hf := P.pos x
  refine ((P.dRatio x).const_mul (a-1)).congr_deriv ?_
  unfold slopeLogW W p
  field_simp
  ring

lemma logW_eq (x : ℝ) : log (P.W x) = log a + (a-1)*log (P.F x) := by
  have ha : 0 < a := by linarith [P.range_a.1]
  rw [W, log_mul ha.ne' (P.w_pos x).ne', w, log_rpow (P.pos x)]

lemma log_lower : ∃ A : ℝ, ∀ x, A - x^2/2 ≤ log (P.F x) := by
  have h := rpow_pos_of_pos (gamma_pos P.range_a) (p a)
  refine ⟨log (γ a ^ p a), fun x => ?_⟩
  have e := log_le_log (mul_pos h (exp_pos _)) (P.below x)
  rw [log_mul h.ne' (exp_pos _).ne', log_exp] at e
  linarith

lemma log_upper {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ A : ℝ, ∀ x, log (P.F x) ≤ A - d*x^2 := by
  obtain ⟨C,hC,h⟩ := P.above d hd hd'
  refine ⟨log C, fun x => ?_⟩
  have e := log_le_log (P.pos x) (h x)
  rw [log_mul hC.ne' (exp_pos _).ne', log_exp] at e
  linarith

/-- The maximum principle applied to log W_b - log W_a. -/
theorem potential_strict (Q : Profile b) (hab : a < b) (y : ℝ) : Q.W y < P.W y := by
  have ha := sub_pos.mpr P.range_a.1
  have hb := sub_pos.mpr Q.range_a.1
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  obtain ⟨d,hd,hd'⟩ := exists_between
    (show max ((a-1)/2/(b-1)) (1/4) < 1/2 by
      rw [max_lt_iff, div_lt_iff₀ hb]; constructor <;> linarith)
  obtain ⟨hd₁,hd₂⟩ := max_lt_iff.mp hd
  have hdec : 0 < (b-1)*d - (a-1)/2 := by
    rw [div_lt_iff₀ hb] at hd₁
    linarith
  obtain ⟨A,hA⟩ := P.log_lower
  obtain ⟨B,hB⟩ := Q.log_upper hd₂ hd'
  let f := fun x => log (Q.W x) - log (P.W x)
  have df (x : ℝ) : HasDerivAt f (Q.slopeLogW x - P.slopeLogW x) x :=
    (Q.dlogW x).sub (P.dlogW x)
  have fc : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  obtain ⟨x,hx⟩ := positive_quadratic_tail_max fc
    (A := log b + (b-1)*B - (log a + (a-1)*A)) hdec (by
      intro t
      unfold f
      rw [Q.logW_eq, P.logW_eq]
      linarith [mul_le_mul_of_nonneg_left (hA t) ha.le,
        mul_le_mul_of_nonneg_left (hB t) hb.le])
  obtain ⟨h1,h2⟩ := second_deriv_nonpos hx df ((Q.dslopeLogW x).sub (P.dslopeLogW x))
  rw [sub_eq_zero] at h1
  rw [h1] at h2
  by_contra! hy
  have hW : P.W x ≤ Q.W x := by
    have e : 0 ≤ f y := sub_nonneg.mpr (log_le_log (P.W_pos y) hy)
    exact (log_le_log_iff (P.W_pos x) (Q.W_pos x)).mp (sub_nonneg.mp (e.trans (hx y)))
  have h₃ : P.slopeLogW x ^ 2 / (b-1) ≤ P.slopeLogW x ^ 2 / (a-1) :=
    div_le_div_of_nonneg_left (sq_nonneg _) ha (by linarith)
  have h₄ : (a-1)/a * P.W x < (b-1)/b * Q.W x := by
    have m : (a-1)/a < (b-1)/b := by rw [div_lt_div_iff₀ ha' hb']; nlinarith
    exact (mul_lt_mul_of_pos_right m (P.W_pos x)).trans_le
      (mul_le_mul_of_nonneg_left hW (div_pos hb hb').le)
  linarith


def flux (x : ℝ) := P.D x + x * P.F x

lemma dflux (x : ℝ) : HasDerivAt P.flux (2 * P.F x * (P.w x - γ a)) x := by
  refine ((P.ode x).add ((hasDerivAt_id' x).mul (P.dF x))).congr_deriv ?_
  rw [P.pow_eq]
  unfold γ
  ring

lemma w_anti : AntitoneOn P.w (Ici 0) := by
  intro x hx y hy hxy
  exact rpow_le_rpow (P.pos y).le (P.falling hx hy hxy) (sub_pos.mpr P.range_a.1).le

/-- In the decreasing part of the flux a negative flux would force F to cross zero. -/
lemma flux_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.flux x := by
  rcases le_total (γ a) (P.w x) with hh | hh
  · have h0 : P.flux 0 = 0 := by simp [flux, P.flat]
    rw [← h0]
    refine inc_of_hasDeriv hx (fun t _ => (P.dflux t).continuousAt.continuousWithinAt) ?_
    intro t ht
    exact ⟨_, P.dflux t, mul_nonneg (mul_pos (by norm_num) (P.pos t)).le
      (sub_nonneg.mpr (hh.trans (P.w_anti ht.1.le hx ht.2.le)))⟩
  have dec (y : ℝ) (hy : x ≤ y) : P.flux y ≤ P.flux x := by
    apply neg_le_neg_iff.mp
    refine inc_of_hasDeriv (f := fun t => -P.flux t) hy
      (fun t _ => (P.dflux t).neg.continuousAt.continuousWithinAt) ?_
    intro t ht
    exact ⟨_, (P.dflux t).neg, neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (by norm_num) (P.pos t)).le
      (sub_nonpos.mpr ((P.w_anti hx (hx.trans ht.1.le) ht.1.le).trans hh)))⟩
  by_contra! hn
  let y := x + P.F x / (-P.flux x)
  have hy : x < y := lt_add_of_pos_right _ (div_pos (P.pos x) (neg_pos.mpr hn))
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope P.F P.D hy
    (fun t _ => (P.dF t).continuousAt.continuousWithinAt) (fun t _ => P.dF t)
  have hd : P.D c ≤ P.flux x :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (hx.trans hc.1.le) (P.pos c).le)) (dec c hc.1.le)
  have e := mul_le_mul_of_nonneg_right hd (sub_pos.mpr hy).le
  rw [eq_div_iff (sub_pos.mpr hy).ne'] at he
  have e' : P.flux x * (y-x) = -P.F x := by
    unfold y
    rw [add_sub_cancel_left]
    field_simp [hn.ne]
  linarith [P.pos y]

theorem U_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.U x := by
  have h : P.U x = P.flux x / P.F x := by
    unfold U flux
    have hp := P.pos x
    field_simp
    ring
  exact h.symm ▸ div_nonneg (P.flux_nonneg hx) (P.pos x).le

/-- A first contact with any level strictly between -1 and 0 rules out
a downward crossing of U(x) - x/2 for x ≥ 10. -/
lemma barrier (ha : 19/10 < a) (h10 : 5 ≤ P.U 10) {y : ℝ} (hy : 10 ≤ y) :
    y/2 ≤ P.U y := by
  by_contra! hn
  have hy' : 10 < y := hy.lt_of_ne (by rintro rfl; linarith)
  obtain ⟨e,h₁,h₂⟩ := exists_between (show max (P.U y-y/2) (-1) < 0 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨h₃,h₄⟩ := max_lt_iff.mp h₁
  let f := fun x => P.U x - x/2 - e
  have df (x) : HasDerivAt f
      (1 - 2/(a-1) + 2*P.w x + (x-P.U x)*P.U x - 1/2) x :=
    ((P.dU x).sub ((hasDerivAt_id' x).div_const 2)).sub_const e
  obtain ⟨x, hx, hz, hp⟩ := first_cross (f := f) hy'
    (fun t _ => (df t).continuousAt.continuousWithinAt)
    (by unfold f; linarith) (by unfold f; linarith)
  have hd := min_deriv_nonpos hx.1 le_rfl (f := f) (by
    intro t ht
    rcases ht.2.eq_or_lt with e' | h
    · exact le_of_eq (congrArg f e'.symm)
    exact hz.le.trans (hp t ⟨ht.1,h⟩).le) (df x).hasDerivWithinAt
  have hk : 2/(a-1) < 3 := by
    rw [div_lt_iff₀ (by linarith : 0 < a-1)]; linarith
  unfold f at hz
  have hm := mul_le_mul (show (5:ℝ) ≤ x-P.U x by linarith [hx.1])
    (show 4 ≤ P.U x by linarith [hx.1]) (by norm_num) (by linarith [hx.1])
  linarith [P.w_pos x]

theorem U_ten_lt (ha : 19/10 < a) : P.U 10 < 5 := by
  by_contra! hn
  let g := fun x => log (P.F x) + x^2/4
  have dg (x) : HasDerivAt g (P.U x - x/2) x := by
    refine (((P.dF x).log (P.pos x).ne').add
      (((hasDerivAt_id' x).pow 2).div_const 4)).congr_deriv ?_
    unfold U
    norm_num
    ring
  obtain ⟨A, hA⟩ := P.log_upper (d := 3/8) (by norm_num) (by norm_num)
  obtain ⟨y,h1,h2⟩ := ((eventually_ge_atTop (10:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop (8*(A - g 10))))).exists
  have e := inc_of_hasDeriv h1 (f := g)
    (fun x _ => (dg x).continuousAt.continuousWithinAt)
    (fun x hx => ⟨_,dg x,sub_nonneg.mpr (P.barrier ha hn hx.1.le)⟩)
  change 8 * (A - g 10) < y^2 at h2
  unfold g at e h2
  linarith [hA y]

end Profile
end StableHeat
