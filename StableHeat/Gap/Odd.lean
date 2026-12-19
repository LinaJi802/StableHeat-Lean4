import StableHeat.Spectral

/-! The first odd eigenfunction has a simple zero at the origin. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form
variable {a l b c d s t x y z h q r ε k B D C R : ℝ} {f v g w V : ℝ → ℝ}


variable (P : Profile a)

lemma oddG_zero : P.oddG 0 = 0 := by rw [P.oddG_eq,P.flat,neg_zero,mul_zero]

lemma oddG_odd (he : Function.Even P.F) : Function.Odd P.oddG := by
  intro x
  rw [P.oddG_eq,P.oddG_eq,P.D_odd he,neg_sq,neg_neg,mul_neg,neg_neg]

lemma oddV_even (he : Function.Even P.F) : Function.Even P.oddV := by
  intro x
  simp only [Profile.oddV,Profile.w,Profile.conjF,he x,neg_sq]

lemma oddG_mono : MonotoneOn P.oddG (Ici 0) := by
  intro x hx y _ hxy
  exact inc_of_hasDeriv hxy (fun z _ => (P.doddG z).continuousAt.continuousWithinAt)
    (fun z hz => ⟨_,P.doddG z,P.oddV_nonneg (le_trans hx hz.1.le)⟩)

lemma oddG_nontrivial : ∃ x ≥ 0, 0 < P.oddG x := by
  by_contra! hn
  have hD (x) (hx : 0 ≤ x) : 0 ≤ P.D x := by
    have h := hn x hx
    rw [P.oddG_eq] at h
    exact neg_nonpos.mp (nonpos_of_mul_nonpos_right h (exp_pos _))
  obtain ⟨A,hA⟩ := P.log_upper (d := 3/8) (by norm_num) (by norm_num)
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((A-log (P.F 0))/(3/8))))).exists
  have inc := inc_of_hasDeriv hx (f := P.F) (fun t _ => (P.dF t).continuousAt.continuousWithinAt)
    (fun t ht => ⟨_,P.dF t,hD t ht.1.le⟩)
  change (A-log (P.F 0))/(3/8) < x^2 at hx'
  linarith [hA x,log_le_log (P.pos 0) inc]

lemma origin_strict (G : Mode P.W l) : P.w 0 < p a := by
  have h := P.lt_p G
  have ode : OdeOn (Ici 0) P.W (p a) P.oddG P.oddV :=
    ⟨fun x _ => (P.doddG x).hasDerivWithinAt,fun x _ => (P.doddV x).hasDerivWithinAt⟩
  have hn (x) (hx : 0 ≤ x) :
      0 ≤ G.g x * P.oddG x * ((P.W x-l)-(P.W x-p a)) :=
    mul_nonneg (mul_nonneg (G.pos x hx).le (P.oddG_nonneg hx)) (by linarith)
  obtain ⟨x,hx,hx'⟩ := oddG_nontrivial P
  have h₁ := G.eqn.wr_nondecreasing ode hx Icc_subset_Ici_self (fun y hy => hn y hy.1.le)
  have h₂ := G.eqn.wr_strict ode (show x < x+1 by linarith) (fun y hy => hx.trans hy.1)
    (fun y hy => mul_pos (mul_pos (G.pos y (hx.trans hy.1.le))
      (hx'.trans_le (oddG_mono P hx (hx.trans hy.1.le) hy.1.le))) (by linarith))
  have h₃ := wr_bound G.finite P.odd_finite (show 0 ≤ x+1 by linarith)
    (A := wr G.g G.v P.oddG P.oddV (x+1)) (fun y hy =>
      G.eqn.wr_nondecreasing ode hy (fun z hz => show 0 ≤ z by linarith [hz.1])
        (fun z hz => hn z (by linarith [hz.1])))
  have h₀ := h₁.trans_lt (h₂.trans_le h₃)
  by_contra! he
  rw [wr,G.flat,Profile.oddV,P.w0_le.antisymm he] at h₀
  simp at h₀

lemma oddV_pos (he : Function.Even P.F) (G : Mode P.W l) (x) : 0 < P.oddV x := by
  have h := ((le_abs_self _).trans ((P.w_bounded he).bound x)).trans_lt (origin_strict P G)
  exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (P.conjF_pos x)

lemma oddG_pos (he : Function.Even P.F) (G : Mode P.W l) (hx : 0 < x) : 0 < P.oddG x := by
  rw [← oddG_zero P]
  exact strictInc_of_hasDeriv hx (fun z _ => (P.doddG z).continuousAt.continuousWithinAt)
    (fun z _ => ⟨_,P.doddG z,oddV_pos P he G z⟩)

lemma oddG_cont : Continuous P.oddG :=
  continuous_iff_continuousAt.mpr fun x => (P.doddG x).continuousAt

lemma oddV_cont : Continuous P.oddV :=
  continuous_iff_continuousAt.mpr fun x => (P.doddV x).continuousAt

lemma odd_mem (he : Function.Even P.F) : H1 P.oddG P.oddV := by
  have h := integrate_even (f := energy P.oddG P.oddV) (by
    intro x
    simp [energy,weight,oddG_odd P he x,oddV_even P he x]) P.odd_finite
  have m₂ (g : ℝ → ℝ) (hg : Continuous g)
      (hb : ∀ x, g x ^ 2 ≤ P.oddG x ^ 2 + P.oddV x ^ 2) : MemLp g 2 m := by
    apply (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    apply gaussian_integrable.mpr
    have hw : Continuous weight := continuous_iff_continuousAt.mpr fun x => (weight_deriv x).continuousAt
    apply h.mono' ((hw.mul (hg.pow 2)).aestronglyMeasurable)
    filter_upwards with x
    rw [Pi.mul_apply,Pi.pow_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos x).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hb x) (weight_pos x).le
  exact ⟨m₂ _ (oddG_cont P) (fun _ => le_add_of_nonneg_right (sq_nonneg _)),
    m₂ _ (oddV_cont P) (fun _ => le_add_of_nonneg_left (sq_nonneg _)),
    weak_of_ac (ac_C1 P.doddG (oddV_cont P)) (.of_forall P.doddG)⟩

end StableHeat.Gap

