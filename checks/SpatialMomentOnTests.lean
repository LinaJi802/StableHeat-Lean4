import checks.CrossFormIdentity
import checks.GaussianPairing
import StableHeat.SPDE.Mollify

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma test_moment (hp : Test φ) : Test (fun t => t * φ t ^ 2) := by
  refine ⟨contDiff_id.mul (hp.1.pow 2),?_⟩
  simp only [sq]
  exact (hp.2.mul_right (f' := φ)).mul_left

lemma moment_formula (hp : Test φ) :
    (∫ t, (t * φ t) ^ 2 ∂m) =
      ∫ t, φ t ^ 2 + 2 * (t * φ t) * deriv φ t ∂m := by
  have ht := test_moment hp
  have h := Heat.stein ht.smooth.bb ht.dint.smooth.bb (fun t => (ht.smooth.diff t).hasDerivAt)
  refine Eq.trans (integral_congr_ae ?_) (h.trans (integral_congr_ae ?_))
  · exact ae_of_all _ fun t => by ring
  refine ae_of_all _ fun t => ?_
  refine ((hasDerivAt_id' t).mul ((hp.smooth.diff t).hasDerivAt.pow 2)).deriv.trans ?_
  simp only [Pi.pow_apply]
  ring

lemma linear_mem (hp : Test φ) : MemLp (fun t => t * φ t) 2 m :=
  (continuous_id'.mul hp.1.continuous).memLp_of_hasCompactSupport hp.2.mul_left

lemma moment_estimate (hp : Test φ) :
    (∫ t, (t * φ t) ^ 2 ∂m) ≤ 2 * normSq φ + 4 * normSq (deriv φ) := by
  have h₁ := Gap.square_int (test_mem hp)
  have h₂ := Gap.square_int (test_dmem hp)
  have h₃ := Gap.square_int (linear_mem hp)
  have h₄ := Gap.prod_int (linear_mem hp) (test_dmem hp)
  have e : (∫ t, (t * φ t) ^ 2 ∂m) ≤
      ∫ t, φ t ^ 2 + (1/2 * (t * φ t) ^ 2 + 2 * (deriv φ t)^2) ∂m := by
    rw [moment_formula hp]
    simp_rw [mul_assoc 2 (_ * φ _)]
    refine integral_mono (h₁.add (h₄.const_mul 2))
      (h₁.add ((h₃.const_mul (1/2:ℝ)).add (h₂.const_mul 2))) ?_
    intro t
    nlinarith only [sq_nonneg (t * φ t - 2 * deriv φ t)]
  have h₅ : Integrable (fun t => 1/2 * (t * φ t) ^ 2 + 2 * (deriv φ t)^2) m :=
    (h₃.const_mul (1/2:ℝ)).add (h₂.const_mul 2)
  rw [integral_add h₁ h₅,
    integral_add (h₃.const_mul (1/2:ℝ)) (h₂.const_mul 2),integral_const_mul,
    integral_const_mul] at e
  unfold normSq
  linarith

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.test_moment
#print axioms Manuscript.Sobolev.moment_formula
#print axioms Manuscript.Sobolev.moment_estimate

