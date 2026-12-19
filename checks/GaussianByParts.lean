import checks.WeakDerivativeIntegral
import checks.WeakDerivativeProducts

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
lemma weighted_local (hf : MemLp f 2 m) :
    LocallyIntegrable (fun x => weight x * f x) volume :=
  (gaussian_integrable.mp (hf.integrable (by norm_num))).locallyIntegrable

lemma weighted_integrable (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    Integrable (fun x => f x * (weight x * g x)) := by
  simpa only [Pi.mul_apply,mul_left_comm (weight _)] using
    gaussian_integrable.mp (hf.integrable_mul hg)

theorem gaussian_by_parts (h₁ : H1 f v) (hg : MemLp g 2 m) (hw : MemLp w 2 m)
    (h₂ : Weak (fun x => weight x * g x) (fun x => weight x * w x)) :
    (∫ x, f x * w x ∂m) + (∫ x, v x * g x ∂m) = 0 := by
  have h := weak_product (local_of_mem h₁.f_mem) (local_of_mem h₁.v_mem) h₁.weak
    (weighted_local hg) (weighted_local hw) h₂
  have hi := weighted_integrable h₁.v_mem hg
  have hj := weighted_integrable h₁.f_mem hw
  have he := weak_integral_zero (weighted_integrable h₁.f_mem hg) (hi.add hj) h
  rw [integral_add' hi hj] at he
  rw [gaussian_integral,gaussian_integral,← mul_add]
  simp_rw [mul_left_comm (weight _) (f _),mul_left_comm (weight _) (v _)]
  rw [add_comm,he,mul_zero]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.weighted_local
#print axioms Manuscript.Sobolev.weighted_integrable
#print axioms Manuscript.Sobolev.gaussian_by_parts

