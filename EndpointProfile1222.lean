import StableHeat.Shooting.Continuity

/-!
# Quadratic endpoint of the shooting equation

At α = 2 the profile and the shooting coordinate w coincide. We retain
the Riccati variable on the positive half-line, then reflect the profile
and its derivative. The interior Profile structure requires α < 2.
-/

noncomputable section
namespace StableHeat.Endpoint1222
open Shooting Set Filter Real Topology

structure Quadratic where
  F : ℝ → ℝ
  D : ℝ → ℝ
  pos : ∀ x, 0 < F x
  even : Function.Even F
  falling : AntitoneOn F (Ici 0)
  flat : D 0 = 0
  flux_nonneg : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ D x + x * F x
  dF : ∀ x, HasDerivAt F (D x) x
  ode : ∀ x, HasDerivAt D (2 * F x ^ (2:ℕ) - 2 * F x - x * D x) x
  below : ∀ x, 1/2 * exp (-(x^2)/2) ≤ F x
  above : ∀ d : ℝ, 1/4 < d → d < 1/2 → ∃ C : ℝ, 0 < C ∧ ∀ x, F x ≤ C * exp (-d*x^2)

structure Half where
  w : ℝ → ℝ
  u : ℝ → ℝ
  init : u 0 = 0
  low : 1/2 ≤ w 0
  nonneg : ∀ t ≥ 0, 0 ≤ w t
  decreasing : AntitoneOn w (Ici 0)
  bounds : Bounds u 0 1
  dw : ∀ t ≥ 0, HasDerivAt w ((u t - t) * w t) t
  du : ∀ t ≥ 0, HasDerivAt u (2 * (w t - 1/2) + (t - u t) * u t) t

namespace Half
variable (B : Half)

def slope (t : ℝ) := (B.u t - t) * B.w t

lemma slope_zero : B.slope 0 = 0 := by simp [slope,B.init]

lemma dslope (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt B.slope (2 * B.w t ^ (2:ℕ) - 2 * B.w t - t * B.slope t) t := by
  refine (((B.du t ht).sub (hasDerivAt_id' t)).mul (B.dw t ht)).congr_deriv ?_
  unfold slope
  simp only [Pi.sub_apply]
  ring

lemma below {x : ℝ} (hx : 0 ≤ x) : 1/2 * exp (-(x^2)/2) ≤ B.w x := by
  have inc : B.w 0 * exp ((1/2)*0^2) ≤ B.w x * exp ((1/2)*x^2) := by
    refine inc_of_hasDeriv hx (f := fun t => B.w t * exp ((1/2)*t^2))
      (fun t ht => ((B.dw t ht.1).mul (dexp_quad (1/2) t)).continuousAt.continuousWithinAt) ?_
    intro t ht
    refine ⟨_,(B.dw t ht.1.le).mul (dexp_quad (1/2) t),?_⟩
    have h := mul_nonneg (mul_nonneg (B.bounds.nonneg t ht.1.le) (B.nonneg t ht.1.le))
      (exp_pos ((1/2)*t^2)).le
    linarith
  rw [show -(x^2)/2 = -((1/2)*x^2) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  exact B.low.trans (by simpa using inc)

lemma pos {x : ℝ} (hx : 0 ≤ x) : 0 < B.w x :=
  (mul_pos (by norm_num : (0:ℝ) < 1/2) (exp_pos _)).trans_le (B.below hx)

lemma above {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ C > 0, ∀ x ≥ 0, B.w x ≤ C * exp (-d*x^2) := by
  let c := 1-2*d
  have h0 : 0 < c := by unfold c; linarith
  have h1 : c < 1 := by unfold c; linarith
  have h2 : 0 < c*(1-c) := mul_pos h0 (by linarith)
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((2*1+c)/(c*(1-c)))))).exists
  have h3 : 2*1+c < c*(1-c)*R^2 := (div_lt_iff₀' h2).mp hR'
  let A := fun x => B.w x * exp (d*x^2)
  have dA (t) (ht : 0 ≤ t) := (B.dw t ht).mul (dexp_quad d t)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (f := A) (fun t ht => (dA t ht.1).continuousAt.continuousWithinAt)
  refine ⟨A u, mul_pos (B.pos hu.1) (exp_pos _),?_⟩
  intro x hx
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  rcases le_total x R with h | h
  · exact hmax (show x ∈ Icc (0:ℝ) R from ⟨hx,h⟩)
  apply le_trans _ (hmax (right_mem_Icc.mpr hR))
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv h (f := fun t => -A t)
    (fun t ht => (dA t (hR.trans ht.1)).neg.continuousAt.continuousWithinAt) ?_
  intro t ht
  have t0 := hR.trans ht.1.le
  refine ⟨_,(dA t t0).neg,?_⟩
  have h4 := B.bounds.slope c h0 h1 t t0 (h3.trans_le
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR t0).mpr ht.1.le) h2.le))
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos (B.pos t0) (exp_pos (d*t^2))).le
  unfold c at h5
  linarith

def reflect : Quadratic where
  F := mirror B.w
  D := oddMirror B.slope
  pos := fun x => B.pos (abs_nonneg x)
  even := by
    intro x
    change B.w |(-x)| = B.w |x|
    rw [abs_neg]
  falling := by
    intro x hx y hy h
    simpa only [mirror,abs_of_nonneg (show 0 ≤ x from hx),abs_of_nonneg (show 0 ≤ y from hy)]
      using B.decreasing hx hy h
  flat := by simp [oddMirror,B.slope_zero]
  flux_nonneg := by
    intro x hx
    rw [oddMirror,ite_eq_left hx,mirror,abs_of_nonneg hx,slope]
    linarith [mul_nonneg (B.bounds.nonneg x hx) (B.nonneg x hx)]
  dF := mirror_deriv (d := B.slope) B.dw B.slope_zero
  ode := by
    intro x
    refine (oddMirror_deriv B.dslope B.slope_zero x).congr_deriv ?_
    unfold mirror oddMirror
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring
  below := fun x => by simpa only [sq_abs,mirror] using B.below (abs_nonneg x)
  above := by
    intro d hd hd'
    obtain ⟨C,hC,e⟩ := B.above hd hd'
    exact ⟨C,hC,fun x => by simpa only [mirror,sq_abs] using e _ (abs_nonneg x)⟩

end Half

/-- Remove clipping on the trajectory selected by the Riccati bounds. -/
theorem of_seed {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (h : Bounds ((nonlinear 2 (by norm_num)).U 1 (1/2) v) 0 1) :
    ∃ Q : Quadratic, ∀ x ≥ 0, Q.F x = (nonlinear 2 (by norm_num)).W 1 (1/2) v x := by
  let P := nonlinear 2 (by norm_num)
  let w := P.W 1 (1/2) v
  let u := P.U 1 (1/2) v
  have hK : P.K = 0 := rfl
  have hC : 1 ≤ P.C := by change (1:ℝ) ≤ 2; norm_num
  have h1 : clip P.C 1 = 1 := clip_eq zero_le_one hC
  have hr : clip P.C (1/2) = 1/2 :=
    clip_eq (by norm_num) ((by norm_num : (1:ℝ)/2 ≤ 1).trans hC)
  have hw (t) (ht : 0 ≤ t) : clip P.C (w t) = w t :=
    clip_eq (P.w_nonneg hv.1 ht) ((P.w_le (.inl hK) ht).trans (hv.2.trans hC))
  have hu (t) (ht : 0 ≤ t) : clip (t+P.K) (u t) = u t :=
    clip_eq (h.nonneg _ ht) (h.upper _ ht)
  have du (t) (ht : 0 ≤ t) : HasDerivAt u (2*(w t-1/2)+(t-u t)*u t) t := by
    apply (P.dU 1 (1/2) v ht).congr_deriv
    dsimp only [u,w] at *
    rw [hw t ht,hu t ht,hr,show P.V t = 0 from rfl,add_zero]
  have dw (t) (ht : 0 ≤ t) : HasDerivAt w ((u t-t)*w t) t := by
    apply (P.dW 1 (1/2) v ht).congr_deriv
    dsimp only [u,w] at *
    rw [hw t ht,hu t ht,h1,one_mul]
  have h0 : u 0 = 0 := P.initial_U _ _ _
  have low : 1/2 ≤ w 0 := by
    have eg : γ 2 = 1/2 := by norm_num [γ,p]
    rw [← eg]
    exact Nonlinear.origin (a := 2) (v := w) h0 h.nonneg (by rw [eg]; exact du 0 le_rfl)
  let B : Half := ⟨w,u,h0,low,fun t ht => P.w_nonneg hv.1 ht,P.w_anti (.inl hK),h,dw,du⟩
  refine ⟨B.reflect,fun x hx => ?_⟩
  change w |x| = w x
  rw [abs_of_nonneg hx]

end StableHeat.Endpoint1222

#print axioms StableHeat.Endpoint1222.of_seed
