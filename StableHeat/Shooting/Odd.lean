import StableHeat.Shooting.Ground

/-!
# Simplicity and the upper spectral bound

The odd differentiated solution is a second trial function at p.
A comparison of quotients avoids a separate oscillation theorem.
-/
noncomputable section
namespace StableHeat
open Set Real MeasureTheory Filter Topology

namespace Mode
variable {W f u : ℝ → ℝ} {l m : ℝ} (G : Mode W l)

theorem ratio_le (h : OdeOn (Ici 0) W m f u)
    (fin : IntegrableOn (energy f u) (Ici 0))
    (horder : ∀ x ≥ 0, 0 ≤ f x*(l-m)) {x : ℝ} (hx : 0 ≤ x) :
    f x / G.g x ≤ f 0 / G.g 0 := by
  have hw (t) (ht : 0 ≤ t) : wr f u G.g G.v t ≤ 0 := by
    apply wr_bound fin G.finite ht
    intro y hy
    apply h.wr_nondecreasing G.eqn hy (fun _ hz => ht.trans hz.1)
    intro z hz
    have hz0 := ht.trans hz.1.le
    linarith [mul_nonneg (horder z hz0) (G.pos z hz0).le]
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv hx (f := fun t => -(f t/G.g t))
    (fun t ht => ((h.continuous t ht.1).div (G.eqn.continuous t ht.1)
      (G.pos t ht.1).ne').neg.mono Icc_subset_Ici_self) ?_
  intro t ht
  have hb := Ioi_mem_nhds ht.1
  have hs : Ici (0:ℝ) ∈ 𝓝 t := mem_of_superset hb Ioi_subset_Ici_self
  have h₁ := (h.dg t ht.1.le).hasDerivAt hs
  have h₂ := (G.eqn.dg t ht.1.le).hasDerivAt hs
  refine ⟨_,(h₁.div h₂ (G.pos t ht.1.le).ne').neg,neg_nonneg.mpr ?_⟩
  exact div_nonpos_of_nonpos_of_nonneg
    (nonpos_of_mul_nonpos_right (hw t ht.1.le) (weight_pos t)) (sq_nonneg _)

/-- Every finite-energy solution at the ground eigenvalue is proportional
to the positive one on the positive half-line, even without a sign on f. -/
theorem proportional (h : OdeOn (Ici 0) W l f u)
    (fin : IntegrableOn (energy f u) (Ici 0)) {x : ℝ} (hx : 0 ≤ x) :
    f x = (f 0/G.g 0)*G.g x := by
  have e := G.ratio_le h fin (by simp) hx
  have hn : OdeOn (Ici 0) W l (-f) (-u) := by
    refine ⟨fun t ht => (h.dg t ht).neg,fun t ht => ?_⟩
    exact (h.dv t ht).neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hi : IntegrableOn (energy (-f) (-u)) (Ici 0) := by
    have he : energy (-f) (-u) = energy f u := by ext; simp [energy]
    rwa [he]
  have e' := G.ratio_le hn hi (by simp) hx
  rw [Pi.neg_apply,Pi.neg_apply,neg_div,neg_div,neg_le_neg_iff] at e'
  exact (div_eq_iff (G.pos _ hx).ne').mp (e.antisymm e')

end Mode

namespace Profile
variable {a : ℝ} (P : Profile a)

def oddG (x : ℝ) := x*P.conjF x - P.conjV x
def oddV (x : ℝ) := 2*(p a-P.w x)*P.conjF x

lemma oddG_eq (x : ℝ) : P.oddG x = exp ((1/2)*x^2)*(-P.D x) := by
  unfold oddG conjF conjV flux
  ring

lemma oddG_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.oddG x := by
  rw [P.oddG_eq]
  exact mul_nonneg (exp_pos _).le (neg_nonneg.mpr (P.D_nonpos hx))

lemma oddV_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ P.oddV x := by
  have h := (P.w_anti self_mem_Ici hx hx).trans P.w0_le
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (P.conjF_pos x).le

lemma doddG (x : ℝ) : HasDerivAt P.oddG (P.oddV x) x := by
  refine (((hasDerivAt_id' x).mul (P.dconjF x)).sub (P.dconjV x)).congr_deriv ?_
  unfold oddV γ
  ring

lemma doddV (x : ℝ) : HasDerivAt P.oddV (x*P.oddV x+2*(P.W x-p a)*P.oddG x) x := by
  refine (((((P.dw x).const_sub (p a)).const_mul 2)).mul (P.dconjF x)).congr_deriv ?_
  have hf := P.pos x
  have e : (P.U x-x)*P.conjF x = -P.oddG x := by
    rw [P.oddG_eq,U,conjF]
    field_simp
    ring
  unfold oddV W
  unfold oddG at *
  linear_combination -2 * (a-1) * P.w x * e

lemma odd_finite : IntegrableOn (energy P.oddG P.oddV) (Ici 0) := by
  obtain ⟨C,hC,h⟩ := P.conjF_bound
  have hp := one_lt_p P.range_a
  have hp0 : 0 < p a := by linarith
  apply energy_of_slow (C := 2*p a*C)
    (fun x _ => (P.doddG x).continuousAt.continuousWithinAt)
    (fun x _ => (P.doddV x).continuousAt.continuousWithinAt)
  · intro x hx
    rw [abs_of_nonneg (P.oddG_nonneg hx),slow,oddG]
    have e : 0 ≤ P.conjV x := mul_nonneg (exp_pos _).le (P.flux_nonneg hx)
    have u : x ≤ 2*p a*(1+x) := by nlinarith
    have d := mul_le_mul u (h x) (P.conjF_pos x).le (by positivity)
    linarith
  · intro x hx
    rw [abs_of_nonneg (P.oddV_nonneg hx),slow,oddV]
    have u : 2*(p a-P.w x) ≤ 2*p a*(1+x) := by nlinarith [P.w_pos x]
    have d := mul_le_mul u (h x) (P.conjF_pos x).le (by positivity)
    linarith

theorem lt_p {l : ℝ} (G : Mode P.W l) : l < p a := by
  by_contra! hn
  have ode : OdeOn (Ici 0) P.W (p a) P.oddG P.oddV :=
    ⟨fun x _ => (P.doddG x).hasDerivWithinAt,fun x _ => (P.doddV x).hasDerivWithinAt⟩
  have hD (x) (hx : 0 ≤ x) : 0 ≤ P.D x := by
    have e := G.ratio_le ode P.odd_finite (fun _ ht =>
      mul_nonneg (P.oddG_nonneg ht) (sub_nonneg.mpr hn)) hx
    rw [P.oddG_eq 0,P.flat,neg_zero,mul_zero,zero_div,P.oddG_eq,
      div_le_iff₀ (G.pos x hx),zero_mul] at e
    exact neg_nonpos.mp (nonpos_of_mul_nonpos_right e (exp_pos _))
  obtain ⟨A,hA⟩ := P.log_upper (d := 3/8) (by norm_num) (by norm_num)
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((A-log (P.F 0))/(3/8))))).exists
  have inc := inc_of_hasDeriv hx (f := P.F) (fun t _ => (P.dF t).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_,P.dF t,hD t ht.1.le⟩)
  change (A-log (P.F 0))/(3/8) < x^2 at hx'
  linarith [hA x,log_le_log (P.pos 0) inc]

theorem rates {l : ℝ} (G : Mode P.W l) :
    0 < ρ a l ∧ ρ a l < 1/2 ∧ 0 < q a l ∧
    q a l < (a-1)/(3-a) ∧ (a-1)/(3-a) < a-1 :=
  exponent_bounds P.range_a (P.gamma_lt G) (P.lt_p G)

end Profile
end StableHeat
