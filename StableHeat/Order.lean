import StableHeat.Trial

/-!
# Order for the first two shooting equations

The coefficient of the off-diagonal term in the first difference equation
uses the true positive profile. In particular no sign assumption on an
approximate trial is needed. The proof also handles equal initial values.
-/
noncomputable section
namespace StableHeat
open Set Real

section Cooperative
variable {T : ℝ} {f g A B C D : ℝ → ℝ}

private lemma component {M : ℝ}
    (eqn : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (A t * f t + B t * g t) (Icc 0 T) t)
    (h0 : 0 ≤ f 0) (hb : ∀ t ∈ Icc 0 T, 0 ≤ B t)
    (hM : ∀ t ∈ Icc 0 T, A t + B t < M)
    (t : ℝ) (ht : t ∈ Icc 0 T)
    (hmin : ∀ y ∈ Icc 0 T, exp (-M*t) * f t ≤ exp (-M*y) * f y)
    (hother : exp (-M*t) * f t ≤ exp (-M*t) * g t) :
    0 ≤ exp (-M*t) * f t := by
  by_contra! h
  have hf := neg_of_mul_neg_right h (exp_pos _).le
  have ht' : 0 < t := ht.1.lt_of_ne (by rintro rfl; exact hf.not_ge h0)
  have he := min_deriv_nonpos ht' ht.2 (f := fun x => exp (-M*x) * f x)
    hmin ((((hasDerivAt_id' t).const_mul (-M)).exp).hasDerivWithinAt.mul (eqn t ht))
  have h₁ := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hother (exp_pos _)) (hb t ht)
  have h₂ := mul_lt_mul_of_neg_right (hM t ht) hf
  have h₃ : 0 < A t * f t + B t * g t - M*f t := by linarith
  exact (mul_pos (exp_pos (-M*t)) h₃).not_ge (by linarith)

private lemma coef_bound (hc : ContinuousOn A (Icc 0 T)) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, A t < M := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨K+1, fun t ht => (hK (mem_image_of_mem A ht)).trans_lt (lt_add_one _)⟩

theorem cooperative (hT : 0 ≤ T)
    (df : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (A t*f t + B t*g t) (Icc 0 T) t)
    (dg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (C t*f t + D t*g t) (Icc 0 T) t)
    (hf : 0 ≤ f 0) (hg : 0 ≤ g 0) (hb : ∀ t ∈ Icc 0 T, 0 ≤ B t)
    (hc : ∀ t ∈ Icc 0 T, 0 ≤ C t)
    (ha' : ContinuousOn A (Icc 0 T)) (hb' : ContinuousOn B (Icc 0 T))
    (hc' : ContinuousOn C (Icc 0 T)) (hd' : ContinuousOn D (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t ∧ 0 ≤ g t ∧ (0 < f 0 → 0 < f t) := by
  obtain ⟨M₁,h₁⟩ := coef_bound (ha'.add hb')
  obtain ⟨M₂,h₂⟩ := coef_bound (hd'.add hc')
  let M := max M₁ M₂
  have h₃ (t) (ht : t ∈ Icc 0 T) : A t + B t < M :=
    lt_of_lt_of_le (h₁ t ht) (le_max_left _ _)
  have h₄ (t) (ht : t ∈ Icc 0 T) : D t + C t < M :=
    lt_of_lt_of_le (h₂ t ht) (le_max_right _ _)
  have fc : ContinuousOn f (Icc 0 T) := fun t ht => (df t ht).continuousWithinAt
  have gc : ContinuousOn g (Icc 0 T) := fun t ht => (dg t ht).continuousWithinAt
  have ec : Continuous (fun t => exp (-M*t)) := by fun_prop
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    (ec.continuousOn.mul fc)
  obtain ⟨v,hv,hmin'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    (ec.continuousOn.mul gc)
  have m0 : 0 ≤ exp (-M*u) * f u ∧ 0 ≤ exp (-M*v) * g v := by
    rcases le_total (exp (-M*u)*f u) (exp (-M*v)*g v) with h | h
    · have e := component df hf hb h₃ u hu (fun _ hy => hmin hy) (h.trans (hmin' hu))
      exact ⟨e,e.trans h⟩
    · have dg' (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt g
          (D t*g t+C t*f t) (Icc 0 T) t := (dg t ht).congr_deriv (add_comm _ _)
      have e := component dg' hg hc h₄ v hv (fun _ hy => hmin' hy) (h.trans (hmin hv))
      exact ⟨e.trans h,e⟩
  have fn (t) (ht : t ∈ Icc 0 T) : 0 ≤ f t :=
    nonneg_of_mul_nonneg_right (m0.1.trans (hmin ht)) (exp_pos _)
  have gn (t) (ht : t ∈ Icc 0 T) : 0 ≤ g t :=
    nonneg_of_mul_nonneg_right (m0.2.trans (hmin' ht)) (exp_pos _)
  intro t ht
  refine ⟨fn t ht,gn t ht, fun h => ?_⟩
  obtain ⟨K,hK⟩ := coef_bound ha'.neg
  have hu' := inc_of_hasDeriv ht.1 (f := fun x => exp (K*x)*f x)
    ((show Continuous (fun x : ℝ => exp (K*x)) by fun_prop).continuousOn.mul
      (fc.mono (Icc_subset_Icc_right ht.2))) (by
    intro x hx
    have hx' : x ∈ Icc (0:ℝ) T := ⟨hx.1.le,hx.2.le.trans ht.2⟩
    have e := ((hasDerivAt_id' x).const_mul K).exp.mul
      ((df x hx').hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)))
    refine ⟨_,e,?_⟩
    have hk : 0 ≤ K + A x := by have s : -A x < K := hK x hx'; linarith
    have hp := mul_nonneg (exp_pos (K*x)).le
      (add_nonneg (mul_nonneg hk (fn x hx')) (mul_nonneg (hb x hx') (gn x hx')))
    linarith)
  exact pos_of_mul_pos_right ((mul_pos (exp_pos _) h).trans_le hu') (exp_pos _).le

end Cooperative

/-- Actual solution of (eq:shoot) on [0,10]. -/
structure Shot (a w₀ : ℝ) where
  w : ℝ → ℝ
  u : ℝ → ℝ
  g : ℝ → ℝ
  v : ℝ → ℝ
  init_w : w 0 = w₀
  init_u : u 0 = 0
  init_g : g 0 = 1
  init_v : v 0 = 0
  dw : ∀ x ∈ Icc (0:ℝ) 10,
    HasDerivWithinAt w ((a-1)*(u x-x)*w x) (Icc 0 10) x
  du : ∀ x ∈ Icc (0:ℝ) 10,
    HasDerivWithinAt u (1-2/(a-1)+2*w x+(x-u x)*u x) (Icc 0 10) x
  ode : OdeOn (Icc 0 10) (fun x => a*w x) 1 g v

namespace Shot
variable {a w₀ : ℝ} (S : Shot a w₀) (P : Profile a)

theorem order (r : ℝ) (hr : 0 ≤ r * (S.w 0 - P.w 0)) :
    ∀ t ∈ Icc (0:ℝ) 10, 0 ≤ r*(S.w t - P.w t) ∧ 0 ≤ r*(S.u t - P.U t) ∧
      (0 < r*(S.w 0 - P.w 0) → 0 < r*(S.w t - P.w t)) := by
  have c : ContinuousOn S.u (Icc 0 10) := fun t ht => (S.du t ht).continuousWithinAt
  have c' : Continuous P.U :=
    continuous_iff_continuousAt.mpr fun t => (P.dU t).continuousAt
  have c'' : Continuous P.w :=
    continuous_iff_continuousAt.mpr fun t => (P.dw t).continuousAt
  refine cooperative (by norm_num : (0:ℝ) ≤ 10)
    (f := fun t => r*(S.w t-P.w t)) (g := fun t => r*(S.u t-P.U t))
    (A := fun t => (a-1)*(S.u t-t)) (B := fun t => (a-1)*P.w t)
    (C := fun _ => 2) (D := fun t => t-S.u t-P.U t)
    ?_ ?_ hr (by simp [S.init_u]) (fun t _ =>
      mul_nonneg (sub_pos.mpr P.range_a.1).le (P.w_pos t).le)
    (fun _ _ => by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · intro t ht
    refine (((S.dw t ht).sub (P.dw t).hasDerivWithinAt).const_mul r).congr_deriv ?_
    ring
  · intro t ht
    refine (((S.du t ht).sub (P.dU t).hasDerivWithinAt).const_mul r).congr_deriv ?_
    ring

theorem below (h : S.u 10 < 0) : ∀ x ∈ Icc (0:ℝ) 10, a*S.w x < P.W x := by
  have init : S.w 0 < P.w 0 := by
    by_contra! he
    have hu := (S.order P 1 (by linarith) 10 ⟨by norm_num,le_rfl⟩).2.1
    linarith [P.U_nonneg (x := 10) (by norm_num)]
  intro x hx
  have e := (S.order P (-1) (by linarith) x hx).2.2 (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith : S.w x < P.w x) (by linarith [P.range_a.1])

theorem above (ha : 19/10 < a) (h : 5 < S.u 10) :
    ∀ x ∈ Icc (0:ℝ) 10, P.W x < a*S.w x := by
  have init : P.w 0 < S.w 0 := by
    by_contra! he
    have hu := (S.order P (-1) (by linarith) 10 ⟨by norm_num,le_rfl⟩).2.1
    linarith [P.U_ten_lt ha]
  intro x hx
  have e := (S.order P 1 (by linarith) x hx).2.2 (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith : P.w x < S.w x) (by linarith [P.range_a.1])

def GoodLower : Prop := S.u 10 < 0 ∧ (∀ x ∈ Icc (0:ℝ) 10, 0 < S.g x) ∧
    20*S.g 10 < 99*S.v 10

def GoodUpper : Prop := 5 < S.u 10 ∧ S.g 10 < 0

theorem lower_sign {l : ℝ} (G : Mode P.W l) (h : S.GoodLower) : 1 < l :=
  G.from_lower (fun x _ => (P.W_pos x).le) S.ode S.init_v h.2.1 (S.below P h.1) h.2.2

theorem upper_sign {l : ℝ} (G : Mode P.W l) (ha : 19/10 < a) (h : S.GoodUpper) : l < 1 :=
  G.from_upper S.ode S.init_v (by rw [S.init_g]; norm_num) h.2 (S.above P ha h.1)

end Shot
end StableHeat
