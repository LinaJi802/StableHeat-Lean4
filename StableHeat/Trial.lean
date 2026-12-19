import StableHeat.Sturm

/-! The two comparison tests in Proposition 2.14, Step 2. -/
noncomputable section
namespace StableHeat
open Real Set MeasureTheory

def poly (x : ℝ) := x^2-1
def dpoly (x : ℝ) := 2*x

lemma poly_ode : OdeOn (Ici 0) (fun _ => 0) 1 poly dpoly := by
  constructor
  · intro x _
    refine (((hasDerivAt_id' x).pow 2).sub_const 1).hasDerivWithinAt.congr_deriv ?_
    simp [dpoly]
  · intro x _
    refine ((hasDerivAt_id' x).const_mul 2).hasDerivWithinAt.congr_deriv ?_
    unfold dpoly poly
    ring

lemma gaussian_moment (n : ℕ) {d : ℝ} (hd : 0 < d) :
    Integrable (fun x : ℝ => x^n * exp (-d*x^2)) := by
  simpa only [rpow_natCast_mul, rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hd (s := (n:ℝ)) (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])

lemma poly_finite : IntegrableOn (energy poly dpoly) (Ici 0) := by
  have h := (gaussian_moment 4 (d := 1/2) (by norm_num)).add
    (((gaussian_moment 2 (d := 1/2) (by norm_num)).const_mul (2:ℝ)).add
       (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)))
  apply Integrable.integrableOn
  apply h.congr
  filter_upwards with x
  simp only [Pi.add_apply, energy, weight, poly, dpoly]
  ring_nf

namespace Mode
variable {W V g v : ℝ → ℝ} {l : ℝ}

/-- The lower shot gives an upward Wronskian crossing at the joining point.
The polynomial tail then contradicts integrability of both energies. -/
theorem from_lower (P : Mode W l) (hw : ∀ x ≥ 0, 0 ≤ W x)
    (h : OdeOn (Icc 0 10) V 1 g v)
    (flat : v 0 = 0) (hpos : ∀ x ∈ Icc (0:ℝ) 10, 0 < g x)
    (hV : ∀ x ∈ Icc (0:ℝ) 10, V x < W x)
    (hj : 20*g 10 < 99*v 10) : 1 < l := by
  by_contra! hl
  have h₁ := (P.eqn.mono Icc_subset_Ici_self).wr_strict h
    (by norm_num : (0:ℝ) < 10) (Subset.rfl) fun x hx =>
    mul_pos (mul_pos (P.pos x hx.1.le) (hpos x (Ioo_subset_Icc_self hx)))
      (by linarith [hV x (Ioo_subset_Icc_self hx)])
  have h0 : wr P.g P.v g v 0 = 0 := by simp [wr,P.flat,flat]
  rw [h0, wr] at h₁
  have h₂ := pos_of_mul_pos_right h₁ (weight_pos _).le
  have hg : 0 < g 10 := hpos 10 ⟨by norm_num,le_rfl⟩
  have h₃ : 0 < 99*P.v 10 - 20*P.g 10 := by
    apply pos_of_mul_pos_left _ hg.le
    linarith [mul_lt_mul_of_pos_left hj (P.pos 10 (by norm_num))]
  have h₄ : 0 < wr P.g P.v poly dpoly 10 := by
    apply mul_pos (weight_pos _)
    norm_num [poly,dpoly]
    linarith
  apply h₄.not_ge
  refine wr_bound P.finite poly_finite (b := 10) (by norm_num) fun t ht =>
    P.eqn.wr_nondecreasing poly_ode ht
      (fun y hy => (by linarith [hy.1] : 0 ≤ y)) ?_
  intro x hx
  have he : (10:ℝ) < x := hx.1
  have hx0 : 0 ≤ x := by linarith
  exact mul_nonneg (mul_nonneg (P.pos x hx0).le (by unfold poly; nlinarith))
    (by linarith [hw x hx0])

/-- For the upper shot use the first zero. The Wronskian there is
nonpositive, by the left derivative at a minimum. -/
theorem from_upper (P : Mode W l)
    (h : OdeOn (Icc 0 10) V 1 g v)
    (flat : v 0 = 0) (h0 : 0 < g 0) (h10 : g 10 < 0)
    (hV : ∀ x ∈ Icc (0:ℝ) 10, W x < V x) : l < 1 := by
  by_contra! hl
  obtain ⟨z,hz,hgz,hp⟩ := first_cross (by norm_num : (0:ℝ)<10)
    h.continuous h0 h10.le
  have sub : Icc (0:ℝ) z ⊆ Icc 0 10 := Icc_subset_Icc_right hz.2
  have e := h.wr_strict (P.eqn.mono Icc_subset_Ici_self) hz.1 sub (by
    intro x hx
    exact mul_pos (mul_pos (hp x ⟨hx.1.le,hx.2⟩) (P.pos x hx.1.le))
      (by linarith [hV x (sub (Ioo_subset_Icc_self hx))]))
  have h0' : wr g v P.g P.v 0 = 0 := by simp [wr,P.flat,flat]
  have hv := min_deriv_nonpos hz.1 le_rfl (f := g) (by
    intro y hy
    rcases hy.2.eq_or_lt with eq | lt
    · exact le_of_eq (congrArg g eq.symm)
    exact hgz.le.trans (hp y ⟨hy.1,lt⟩).le)
    ((h.dg z ⟨hz.1.le,hz.2⟩).mono sub)
  rw [h0',wr,hgz,zero_mul,sub_zero] at e
  exact e.not_ge (mul_nonpos_of_nonneg_of_nonpos (weight_pos z).le
    (mul_nonpos_of_nonpos_of_nonneg hv (P.pos z hz.1.le).le))

end Mode
end StableHeat
