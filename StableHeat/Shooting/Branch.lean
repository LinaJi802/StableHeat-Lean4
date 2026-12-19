import StableHeat.Shooting.Select

/-!
# A half-line trajectory defining the self-similar profile
We shoot between the zero input and the constant solution w=p, u=x.
-/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Real Topology

def nonlinear (C : ℝ) (hc : 0 ≤ C) : Problem :=
  ⟨fun _ => 0, continuous_const, C, 0, hc, le_rfl⟩

def seed (a v : ℝ) : State := Problem.initial (a-1) (γ a) v

structure Branch (a : ℝ) where
  ha : a ∈ Ioo (1:ℝ) 2
  w : ℝ → ℝ
  u : ℝ → ℝ
  init : u 0 = 0
  nonneg : ∀ x ≥ 0, 0 ≤ w x
  low : γ a ≤ w 0
  high : w 0 ≤ p a
  decreasing : AntitoneOn w (Ici 0)
  bounds : Bounds u 0 (p a)
  dw : ∀ x ≥ 0, HasDerivAt w ((a-1)*(u x-x)*w x) x
  du : ∀ x ≥ 0, HasDerivAt u (2*(w x-γ a)+(x-u x)*u x) x

namespace Nonlinear
variable {a C : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hc : p a ≤ C)
include ha hc

lemma coeff_bounds :
    0 ≤ C ∧ 0 ≤ a-1 ∧ a-1 ≤ C ∧ 0 < γ a ∧ γ a ≤ C ∧ 0 < p a := by
  have g := gamma_pos ha
  have e : γ a = p a - 1/2 := rfl
  have m := one_lt_p ha
  refine ⟨by linarith, by linarith [ha.1], by linarith [ha.2], g, by linarith, by linarith⟩

lemma constant_sol (hC : 0 ≤ C) (t : ℝ) (ht : 0 ≤ t) :
    (nonlinear C hC).U (a-1) (γ a) (p a) t = t := by
  obtain ⟨_,hb,hb',hr,hr',hp⟩ := coeff_bounds ha hc
  let P := nonlinear C hC
  let f := fun x => ![a-1, γ a, p a, x]
  have h : ∀ x ≥ 0, HasDerivAt f (P.field x (f x)) x := by
    intro x hx
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;>
      simp [f,P,Problem.field,polynomial,Problem.cut,nonlinear,clip_eq hb hb',clip_eq hr.le hr',
        clip_eq hp.le hc,clip_eq hx le_rfl]
    all_goals first | exact hasDerivAt_const _ _ |
      (apply (hasDerivAt_id' x).congr_deriv; unfold γ; ring)
  have e := P.regular.unique h (seed a (p a)) (by rfl) ht
  exact congrFun e 3

lemma chosen (hC : 0 ≤ C) :
    ∃ v ∈ Icc (0:ℝ) (p a), Bounds ((nonlinear C hC).U (a-1) (γ a) v) 0 (p a) := by
  obtain ⟨_,hb,hb',hr,hr',hp⟩ := coeff_bounds ha hc
  let P := nonlinear C hC
  have hK : P.K = 0 := rfl
  have hq (v : ℝ) (hv : v ∈ Icc (0:ℝ) (p a)) (t : ℝ) (ht : 0 ≤ t) :
      P.source (a-1) (γ a) v t = P.W (a-1) (γ a) v t - γ a := by
    have hn := P.w_nonneg (b := a-1) (r := γ a) hv.1 ht
    have hu : P.W (a-1) (γ a) v t ≤ P.C :=
      (P.w_le (.inl hK) ht).trans (hv.2.trans hc)
    rw [Problem.source,clip_eq hn hu,clip_eq hr.le (show γ a ≤ P.C from hr')]
    simp [P,nonlinear]
  refine select (u := P.U (a-1) (γ a)) (q := P.source (a-1) (γ a)) hp.le
    (fun v _ => P.riccati _ _ _) (fun t ht =>
      P.continuous_all ht continuous_const continuous_const continuous_id 3)
    ?_ ?_ ?_
  · intro v hv x hx y hy hxy
    rw [hq v hv x hx,hq v hv y hy]
    exact sub_le_sub (P.w_anti (.inl hK) hx hy hxy) le_rfl
  · intro v hv t ht
    rw [hq v hv t ht]
    have e := P.w_nonneg (b := a-1) (r := γ a) hv.1 ht
    have e' := P.w_le (b := a-1) (r := γ a) (v := v) (.inl hK) ht
    unfold γ at *
    constructor <;> linarith [hv.2]
  · intro t ht
    left
    refine ⟨(P.riccati _ _ _).nonpos ?_ ht, ?_⟩
    · intro x hx
      rw [hq 0 ⟨le_rfl,hp.le⟩ x hx, P.w_zero (.inl hK) hx]
      linarith
    · exact (constant_sol ha hc hC t ht).symm ▸ ht

omit ha hc in
lemma origin {v u : ℝ → ℝ} (h0 : u 0 = 0) (hn : ∀ t ≥ 0, 0 ≤ u t)
    (hd : HasDerivAt u (2*(v 0-γ a)+(0-u 0)*u 0) 0) : γ a ≤ v 0 := by
  by_contra! h
  have h' : 2*(v 0-γ a)+(0-u 0)*u 0 < 0 := by rw [h0]; linarith
  have incl : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun _ hy => (ne_of_gt hy)
  have he := (hd.tendsto_slope.mono_left incl).eventually (gt_mem_nhds h')
  obtain ⟨x,hx,hs⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and he).exists
  rw [slope_def_field,h0,sub_zero,sub_zero] at hs
  exact hs.not_ge (div_nonneg (hn x hx.le) hx.le)

lemma branch_of_bounds {hC : 0 ≤ C} {v : ℝ} (hv : v ∈ Icc (0:ℝ) (p a))
    (h : Bounds ((nonlinear C hC).U (a-1) (γ a) v) 0 (p a)) :
    ∃ B : Branch a, B.w = (nonlinear C hC).W (a-1) (γ a) v ∧
      B.u = (nonlinear C hC).U (a-1) (γ a) v := by
  let P := nonlinear C hC
  let w := P.W (a-1) (γ a) v
  let u := P.U (a-1) (γ a) v
  obtain ⟨_,hb,hb',hr,hr',hp⟩ := coeff_bounds ha hc
  have hK : P.K = 0 := rfl
  have hw (t) (ht : 0 ≤ t) : clip P.C (w t) = w t :=
    clip_eq (P.w_nonneg hv.1 ht) ((P.w_le (.inl hK) ht).trans (hv.2.trans hc))
  have hu (t) (ht : 0 ≤ t) : clip (t+P.K) (u t) = u t :=
    clip_eq (h.nonneg _ ht) (h.upper _ ht)
  have du (t) (ht : 0 ≤ t) : HasDerivAt u (2*(w t-γ a)+(t-u t)*u t) t := by
    apply (P.dU (a-1) (γ a) v ht).congr_deriv
    dsimp only [u,w] at *
    rw [hw t ht,hu t ht,clip_eq hr.le (show γ a ≤ P.C from hr'),show P.V t = 0 from rfl,add_zero]
  have h0 : u 0 = 0 := P.initial_U _ _ _
  refine ⟨⟨ha,w,u,h0,fun t ht => P.w_nonneg hv.1 ht,origin h0 h.nonneg (du 0 le_rfl),
    by unfold w; rw [P.initial_W]; exact hv.2,P.w_anti (.inl hK),h,?_,du⟩,rfl,rfl⟩
  intro t ht
  apply (P.dW _ _ _ ht).congr_deriv
  dsimp only [u,w] at *
  rw [hw t ht,hu t ht,clip_eq hb (show a-1 ≤ P.C from hb')]

end Nonlinear

theorem exists_branch {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) : Nonempty (Branch a) := by
  obtain ⟨v,hv,h⟩ := Nonlinear.chosen ha le_rfl (by linarith [one_lt_p ha])
  obtain ⟨B,_,_⟩ := Nonlinear.branch_of_bounds ha le_rfl hv h
  exact ⟨B⟩

end StableHeat.Shooting
