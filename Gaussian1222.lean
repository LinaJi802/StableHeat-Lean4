import Stable1222

/-!
# The factor of two in Remark 2.15

The data below specify the quadratic branching convention z²/2 in ODE
coordinates. We prove existence in this class and identify its profile
and positive-mode exponent. No result from the cited paper is postulated.
-/

noncomputable section
namespace Manuscript.Stable1222
open Set Real Filter Topology
open StableHeat.Endpoint1222

/-- The same decay and boundary class as Quadratic, with half branching rate. -/
structure HalfRate (H D : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 < H x
  even : Function.Even H
  falling : AntitoneOn H (Ici 0)
  flat : D 0 = 0
  flux_nonneg : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ D x + x * H x
  dH : ∀ x, HasDerivAt H (D x) x
  ode : ∀ x, HasDerivAt D (H x ^ 2 - 2 * H x - x * D x) x
  below : ∀ x, exp (-(x^2)/2) ≤ H x
  above : ∀ d : ℝ, 1/4 < d → d < 1/2 → ∃ C > 0, ∀ x, H x ≤ C * exp (-d*x^2)

theorem half_rate_exists : HalfRate V₂ (fun x => 2 * quadratic.D x) := by
  refine ⟨V₂_pos,V₂_even,V₂_anti,by simp [quadratic.flat],?_,?_,?_,?_,?_⟩
  · intro x hx
    unfold V₂
    linarith [quadratic.flux_nonneg hx]
  · intro x
    exact (quadratic.dF x).const_mul (2:ℝ)
  · intro x
    refine ((quadratic.ode x).const_mul (2:ℝ)).congr_deriv ?_
    unfold V₂
    ring
  · intro x
    unfold V₂
    linarith [quadratic.below x]
  · intro d hd hd'
    obtain ⟨C,hC,h⟩ := quadratic.above d hd hd'
    refine ⟨2*C,by positivity,fun x => ?_⟩
    unfold V₂
    linarith [h x]

def HalfRate.rescale {H D : ℝ → ℝ} (h : HalfRate H D) : Quadratic where
  F x := (1/2:ℝ) * H x
  D x := (1/2:ℝ) * D x
  pos x := mul_pos (by norm_num) (h.pos x)
  even x := congrArg (fun y : ℝ => (1/2:ℝ) * y) (h.even x)
  falling _ hx _ hy hxy := mul_le_mul_of_nonneg_left (h.falling hx hy hxy) (by norm_num)
  flat := by simp [h.flat]
  flux_nonneg := by
    intro x hx
    linarith [h.flux_nonneg hx]
  dF x := (h.dH x).const_mul (1/2:ℝ)
  ode x := by
    refine ((h.ode x).const_mul (1/2:ℝ)).congr_deriv ?_
    ring
  below x := mul_le_mul_of_nonneg_left (h.below x) (by norm_num)
  above := by
    intro d hd hd'
    obtain ⟨C,hC,hb⟩ := h.above d hd hd'
    exact ⟨C/2,by positivity,fun x => by linarith [hb x]⟩

theorem half_rate_unique {H D : ℝ → ℝ} (h : HalfRate H D) : H = V₂ := by
  funext x
  have he := congrFun (quadratic_unique h.rescale) x
  change (1/2:ℝ) * H x = quadratic.F x at he
  unfold V₂
  linarith

/-- The sign convention for l is the positive eigenvalue of minus the generator. -/
theorem half_rate_exponent {H D : ℝ → ℝ} {l : ℝ}
    (h : HalfRate H D) (g : StableHeat.Mode H l) :
    H = V₂ ∧ l = Λ₂ ∧ l ∈ Ioo (1/2:ℝ) 1 ∧ Tendsto Λ (𝓝[<] (2:ℝ)) (𝓝 l) := by
  have hh := half_rate_unique h
  rw [hh] at g
  obtain ⟨G⟩ := ground_two
  have hl := g.unique G.toMode
  exact ⟨hh,hl,hl.symm ▸ range_two,hl.symm ▸ gaussian_limit⟩

end Manuscript.Stable1222

#print axioms Manuscript.Stable1222.half_rate_exists
#print axioms Manuscript.Stable1222.half_rate_unique
#print axioms Manuscript.Stable1222.half_rate_exponent
