import checks.WeightedDivergence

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

lemma gauge_cross (V f v g w : ℝ → ℝ) :
    Gap.cross V (gauge f) (gauge v) (gauge g) (gauge w) =
      fun t => Z * (weight t * Gap.cross V f v g w t) := by
  ext t
  simp only [Gap.cross,gauge_product]
  ring

lemma cross_integrable (hV : Form.Bounded V) (hf : H1 f v) (hg : H1 g w) :
    Integrable (Gap.cross V (gauge f) (gauge v) (gauge g) (gauge w)) := by
  rw [gauge_cross]
  exact (gaussian_integrable.mp
    (Gap.cross_int hV hf.f_mem hf.v_mem hg.f_mem hg.v_mem)).const_mul _

theorem change_form (hV : Form.Bounded V) (hf : H1 f v) (hg : H1 g w) :
    Integrable (oscillatorForm V (gauge f) (flatDerivative f v) (gauge g) (flatDerivative g w)) ∧
    (∫ t, oscillatorForm V (gauge f) (flatDerivative f v) (gauge g) (flatDerivative g w) t) =
      ∫ t, Gap.cross V f v g w t ∂m := by
  have he :
      oscillatorForm V (gauge f) (flatDerivative f v) (gauge g) (flatDerivative g w) =
      fun t => Gap.cross V (gauge f) (gauge v) (gauge g) (gauge w) t -
        1/4 * productTrace (gauge f) (flatDerivative f v) (gauge g) (flatDerivative g w) t :=
    funext fun t => eq_sub_of_add_eq (oscillator_identity V f v g w t).symm
  have hi := cross_integrable hV hf hg
  have hj := (trace_integrable (gauge_domain hf) (gauge_domain hg)).const_mul (1/4:ℝ)
  rw [he]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_const_mul,trace_zero (gauge_domain hf) (gauge_domain hg),
    mul_zero,sub_zero,gauge_cross,integral_const_mul,gaussian_integral]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.gauge_cross
#print axioms Manuscript.Sobolev.cross_integrable
#print axioms Manuscript.Sobolev.change_form

