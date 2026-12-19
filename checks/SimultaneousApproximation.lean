import checks.GaussianGraphEquality

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
lemma integral_limit {x : ℕ → Space} {y : Space} {p : ℕ → ℝ → ℝ}
    (hx : Tendsto x atTop (𝓝 y)) (he : ∀ n, ⇑(x n) =ᵐ[m] p n) (hy : ⇑y =ᵐ[m] f) :
    Tendsto (fun n => ∫ t, (p n t - f t)^2 ∂m) atTop (𝓝 0) := by
  have h := (hx.sub_const y).norm.pow 2
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  apply h.congr'
  refine .of_forall fun n => ?_
  have e := (Lp.coeFn_sub (x n) y).trans ((he n).sub hy)
  simpa only [real_inner_self_eq_norm_sq,Pi.sub_apply,sq] using scalar e e

/-- Smooth compactly supported functions approximate f and their classical
derivatives approximate its weak derivative in the same Gaussian L² norm. -/
theorem test_density (h : H1 f v) :
    ∃ p : ℕ → ℝ → ℝ, (∀ n, Test (p n)) ∧
      Tendsto (fun n => ∫ x, (p n x - f x)^2 ∂m) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (p n) x - v x)^2 ∂m) atTop (𝓝 0) := by
  have he := as_pair h
  change _ ∈ closure (core : Set Pair) at he
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp he
  choose p hp hx hy using (show ∀ n, inCore (z n) from hz)
  exact ⟨p,hp,
    integral_limit (((WithLp.continuous_fst 2 Space Space).tendsto _).comp hl) hx (entry_ae h.f_mem),
    integral_limit (((WithLp.continuous_snd 2 Space Space).tendsto _).comp hl) hy (entry_ae h.v_mem)⟩

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.integral_limit
#print axioms Manuscript.Sobolev.test_density

