import StableHeat.Shooting.Construct
import StableHeat.Order

/-! Gaussian energy of profile-derived eigenfunctions and strict comparison. -/
noncomputable section
namespace StableHeat
open Set Filter Topology Real MeasureTheory

def slow (C x : ℝ) := C*(1+x)*exp (x^2/8)

theorem energy_of_slow {g v : ℝ → ℝ} {C : ℝ}
    (cg : ContinuousOn g (Ici 0)) (cv : ContinuousOn v (Ici 0))
    (hg : ∀ t ≥ 0, |g t| ≤ slow C t) (hv : ∀ t ≥ 0, |v t| ≤ slow C t) :
    IntegrableOn (energy g v) (Ici 0) := by
  have h := ((integrable_exp_neg_mul_sq (b := 1/4) (by norm_num)).add
    (gaussian_moment 2 (d := 1/4) (by norm_num))).const_mul (4*C^2)
  have he : ContinuousOn (energy g v) (Ici 0) := by
    unfold energy weight
    fun_prop
  refine h.integrableOn.mono' (he.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hp := weight_pos x
  have aux {y : ℝ} (h : |y| ≤ slow C x) : y^2 ≤ slow C x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [energy,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp.le
    (add_nonneg (sq_nonneg _) (sq_nonneg _))), Pi.add_apply]
  calc
    _ ≤ weight x * (slow C x ^ 2 + slow C x ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (aux (hg x hx)) (aux (hv x hx))) hp.le
    _ = 2*C^2*(1+x)^2 * exp (-(1/4)*x^2) := by
      have e : weight x * exp (x^2/8)^2 = exp (-(1/4)*x^2) := by
        unfold weight
        rw [sq (exp _), ← exp_add, ← exp_add]
        congr 1
        ring
      rw [← e]
      unfold slow
      ring
    _ ≤ _ := by
      have s := mul_nonneg (mul_nonneg (sq_nonneg C) (sq_nonneg (x-1)))
        (exp_pos (-(1/4)*x^2)).le
      linarith

namespace Profile
variable {a : ℝ} (P : Profile a)

lemma D_nonpos {x : ℝ} (hx : 0 ≤ x) : P.D x ≤ 0 := by
  rw [← (P.dF x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ hx)]
  exact P.falling.derivWithin_nonpos

lemma w0_le : P.w 0 ≤ p a := by
  have e := (P.ode 0).neg
  rw [P.pow_eq] at e
  have hi := e.tendsto_slope
  by_contra! h
  have he : -(2*(P.w 0*P.F 0)-2*p a*P.F 0-0*P.D 0) < 0 := by
    linarith [mul_lt_mul_of_pos_right h (P.pos 0)]
  have incl : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ hy => ne_of_gt hy
  obtain ⟨x,hx,hs⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((hi.mono_left incl).eventually (gt_mem_nhds he))).exists
  rw [slope_def_field,Pi.neg_apply,Pi.neg_apply,P.flat,neg_zero,sub_zero,sub_zero] at hs
  exact hs.not_ge (div_nonneg (neg_nonneg.mpr (P.D_nonpos hx.le)) hx.le)

def conjF (x : ℝ) := exp ((1/2)*x^2)*P.F x
def conjV (x : ℝ) := exp ((1/2)*x^2)*P.flux x

lemma conjF_pos (x : ℝ) : 0 < P.conjF x := mul_pos (exp_pos _) (P.pos x)

lemma dconjF (x : ℝ) : HasDerivAt P.conjF (P.conjV x) x := by
  refine ((Shooting.dexp_quad (1/2) x).mul (P.dF x)).congr_deriv ?_
  unfold conjV flux
  ring

lemma dconjV (x : ℝ) :
    HasDerivAt P.conjV (x*P.conjV x + 2*(P.w x-γ a)*P.conjF x) x := by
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

def baseMode : Mode P.w (γ a) where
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

theorem gamma_lt {l : ℝ} (G : Mode P.W l) : γ a < l := by
  refine G.lt P.baseMode ?_
  intro x _
  unfold W
  nlinarith [P.range_a.1,P.w_pos x]

end Profile
end StableHeat
