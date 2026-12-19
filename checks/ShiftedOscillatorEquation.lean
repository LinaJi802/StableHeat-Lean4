import checks.NoNegativeStates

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

def Q (V : ℝ → ℝ) (t : ℝ) := 2 * (t^2/8 + 3/4 + V t)

lemma Q_continuous (hV : Form.Bounded V) : Continuous (Q V) := by
  have := hV.continuous
  unfold Q
  fun_prop

lemma Q_nonnegative (hn : ∀ t, 0 ≤ V t) (t : ℝ) : 0 ≤ Q V t := by
  have := hn t
  unfold Q
  positivity

lemma Q_local (hV : Form.Bounded V) (hf : MemLp f 2 volume) :
    LocallyIntegrable (fun t => Q V t * f t) volume :=
  (hf.locallyIntegrable (by norm_num)).continuous_mul (Q_continuous hV)

lemma residual_identity (hV : Form.Bounded V) (hf : MemLp f 2 volume) (hφ : Test φ)
    (he : (∫ t, φ t * f t) + (∫ t, action V φ t * f t) = 0) :
    (∫ t, deriv (deriv φ) t * f t) = ∫ t, φ t * (Q V t * f t) := by
  have hi : Integrable (fun t => φ t * f t) := (test_flat hφ).base.integrable_mul hf
  have hj : Integrable (fun t => action V φ t * f t) := (action_mem hV hφ).integrable_mul hf
  have hk := test_lint (Q_local hV hf) hφ
  have e : (fun t => deriv (deriv φ) t * f t) =
      fun t => φ t * (Q V t * f t) - 2 * (φ t * f t + action V φ t * f t) := by
    ext t
    unfold action Q
    ring
  have hs : Integrable (fun t => φ t * f t + action V φ t * f t) := hi.add hj
  rw [e,integral_sub hk (hs.const_mul 2),integral_const_mul,integral_add hi hj,he,mul_zero,sub_zero]

theorem shifted_separates (hV : Form.Bounded V) (hn : ∀ t, 0 ≤ V t)
    (hf : MemLp f 2 volume)
    (he : ∀ φ, Test φ → (∫ t, φ t * f t) + (∫ t, action V φ t * f t) = 0) :
    f =ᵐ[volume] 0 := by
  refine no_state hf (Q_local hV hf)
    (fun φ hφ => residual_identity hV hf hφ (he φ hφ)) ?_
  filter_upwards with t
  rw [← mul_assoc,mul_comm (f t),mul_assoc]
  exact mul_nonneg (Q_nonnegative hn t) (mul_self_nonneg _)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.Q
#print axioms Manuscript.Sobolev.Q_continuous
#print axioms Manuscript.Sobolev.Q_nonnegative
#print axioms Manuscript.Sobolev.Q_local
#print axioms Manuscript.Sobolev.residual_identity
#print axioms Manuscript.Sobolev.shifted_separates

