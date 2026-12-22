import EndpointProfile1222

/-!
# Uniqueness of the positive quadratic profile

Conjugation gives a mode of eigenvalue 1/2 for the potential F. A strict
ordering of the shooting values would persist on the whole half-line and
contradict strict comparison of these eigenvalues.
-/

noncomputable section
namespace StableHeat.Endpoint1222.Quadratic
open Set Real Filter Topology MeasureTheory

variable (P Q : Quadratic)

lemma continuous_F : Continuous P.F :=
  continuous_iff_continuousAt.mpr fun x => (P.dF x).continuousAt

lemma D_nonpos {x : ℝ} (hx : 0 ≤ x) : P.D x ≤ 0 := by
  rw [← (P.dF x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hx)]
  exact P.falling.derivWithin_nonpos

def flux (x : ℝ) := P.D x + x * P.F x

lemma dflux (x : ℝ) : HasDerivAt P.flux (2 * P.F x * (P.F x - 1/2)) x := by
  refine ((P.ode x).add ((hasDerivAt_id' x).mul (P.dF x))).congr_deriv ?_
  ring

def conjF (x : ℝ) := exp ((1/2)*x^2) * P.F x
def conjV (x : ℝ) := exp ((1/2)*x^2) * P.flux x

lemma conjF_pos (x : ℝ) : 0 < P.conjF x := mul_pos (exp_pos _) (P.pos x)

lemma dconjF (x : ℝ) : HasDerivAt P.conjF (P.conjV x) x := by
  refine ((Shooting.dexp_quad (1/2) x).mul (P.dF x)).congr_deriv ?_
  unfold conjV flux
  ring

lemma dconjV (x : ℝ) :
    HasDerivAt P.conjV (x*P.conjV x + 2*(P.F x-1/2)*P.conjF x) x := by
  refine ((Shooting.dexp_quad (1/2) x).mul (P.dflux x)).congr_deriv ?_
  unfold conjF conjV
  ring

lemma conjF_bound : ∃ C > 0, ∀ x, P.conjF x ≤ C * exp (x^2/8) := by
  obtain ⟨C,hC,h⟩ := P.above (3/8) (by norm_num) (by norm_num)
  refine ⟨C,hC,fun x => ?_⟩
  apply (mul_le_mul_of_nonneg_left (h x) (exp_pos ((1/2)*x^2)).le).trans_eq
  rw [mul_left_comm,← exp_add]
  congr 2
  ring

def baseMode : Mode P.F (1/2) where
  g := P.conjF
  v := P.conjV
  pos := fun x _ => P.conjF_pos x
  flat := by simp [conjV,flux,P.flat]
  eqn := ⟨fun x _ => (P.dconjF x).hasDerivWithinAt,
    fun x _ => (P.dconjV x).hasDerivWithinAt⟩
  finite := by
    obtain ⟨C,hC,h⟩ := P.conjF_bound
    apply energy_of_slow (C := C)
      (fun x _ => (P.dconjF x).continuousAt.continuousWithinAt)
      (fun x _ => (P.dconjV x).continuousAt.continuousWithinAt)
    · intro x hx
      rw [abs_of_pos (P.conjF_pos x),slow]
      exact (h x).trans (mul_le_mul_of_nonneg_right (by nlinarith) (exp_pos _).le)
    · intro x hx
      have hp : 0 ≤ P.conjV x := mul_nonneg (exp_pos _).le (P.flux_nonneg hx)
      rw [abs_of_nonneg hp,slow]
      have h₁ : P.conjV x ≤ x*P.conjF x := by
        unfold conjV flux conjF
        linarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos ((1/2)*x^2)).le (P.D_nonpos hx)]
      exact h₁.trans ((mul_le_mul_of_nonneg_left (h x) hx).trans
        (by linarith [mul_pos hC (exp_pos (x^2/8))]))

def U (x : ℝ) := x + P.D x / P.F x

@[simp] lemma U_zero : P.U 0 = 0 := by simp [U,P.flat]

lemma dU (x : ℝ) :
    HasDerivAt P.U (2 * (P.F x - 1/2) + (x - P.U x) * P.U x) x := by
  have h := P.pos x
  refine ((hasDerivAt_id' x).add ((P.ode x).div (P.dF x) h.ne')).congr_deriv ?_
  unfold U
  field_simp
  ring

lemma continuous_U : Continuous P.U :=
  continuous_iff_continuousAt.mpr fun x => (P.dU x).continuousAt

lemma dF_riccati (x : ℝ) : HasDerivAt P.F ((P.U x - x) * P.F x) x := by
  refine (P.dF x).congr_deriv ?_
  rw [U,add_sub_cancel_left,div_mul_cancel₀ _ (P.pos x).ne']

lemma compare (h : Q.F 0 ≤ P.F 0) {t : ℝ} (ht : 0 ≤ t) :
    Q.F t ≤ P.F t ∧ Q.U t ≤ P.U t ∧ (Q.F 0 < P.F 0 → Q.F t < P.F t) := by
  have all := cooperative (f := fun x => P.F x-Q.F x)
    (g := fun x => P.U x-Q.U x)
    (A := fun x => P.U x-x) (B := Q.F)
    (C := fun _ => 2) (D := fun x => x-P.U x-Q.U x) ht
    (fun x _ => ((P.dF_riccati x).sub (Q.dF_riccati x)).hasDerivWithinAt.congr_deriv (by ring))
    (fun x _ => ((P.dU x).sub (Q.dU x)).hasDerivWithinAt.congr_deriv (by ring))
    (sub_nonneg.mpr h) (by simp)
    (fun x _ => (Q.pos x).le) (fun _ _ => by norm_num)
    (P.continuous_U.sub continuous_id).continuousOn Q.continuous_F.continuousOn
    continuousOn_const (((continuous_id.sub P.continuous_U).sub Q.continuous_U).continuousOn)
    t (right_mem_Icc.mpr ht)
  simpa [sub_nonneg,sub_pos] using all

lemma initial_le : P.F 0 ≤ Q.F 0 := by
  by_contra! h
  have bad := P.baseMode.lt Q.baseMode (fun x hx => (P.compare Q h.le hx).2.2 h)
  exact lt_irrefl _ bad

theorem unique_on_half {t : ℝ} (ht : 0 ≤ t) : P.F t = Q.F t :=
  (Q.compare P (P.initial_le Q) ht).1.antisymm (P.compare Q (Q.initial_le P) ht).1

theorem unique_F : P.F = Q.F := by
  funext t
  rcases le_total 0 t with h | h
  · exact P.unique_on_half Q h
  · rw [← P.even t, ← Q.even t]
    exact P.unique_on_half Q (neg_nonneg.mpr h)

end StableHeat.Endpoint1222.Quadratic

#print axioms StableHeat.Endpoint1222.Quadratic.baseMode
#print axioms StableHeat.Endpoint1222.Quadratic.unique_F
