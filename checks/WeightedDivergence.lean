import checks.OscillatorFormDomain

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

def productTrace (f v g w : ℝ → ℝ) (t : ℝ) :=
  f t * g t + v t * (t * g t) + (t * f t) * w t

lemma trace_integrable (hf : Oscillator f v) (hg : Oscillator g w) :
    Integrable (productTrace f v g w) :=
  ((hf.base.integrable_mul hg.base).add (hf.deriv.integrable_mul hg.moment)).add
    (hf.moment.integrable_mul hg.deriv)

theorem trace_zero (hf : Oscillator f v) (hg : Oscillator g w) :
    (∫ t, productTrace f v g w t) = 0 := by
  have hd := weak_product (hf.base.locallyIntegrable (by norm_num))
    (hf.deriv.locallyIntegrable (by norm_num)) hf.weak (hg.base.locallyIntegrable (by norm_num))
    (hg.deriv.locallyIntegrable (by norm_num)) hg.weak
  have he := smooth_product (fun x => hasDerivAt_id' x) continuous_const
    (hf.base.integrable_mul hg.base).locallyIntegrable
    ((hf.deriv.integrable_mul hg.base).add (hf.base.integrable_mul hg.deriv)).locallyIntegrable hd
  have hi : Integrable (fun t => t * (f t * g t)) := by
    refine (hf.moment.integrable_mul hg.base).congr (ae_of_all _ fun t => ?_)
    exact mul_assoc t (f t) (g t)
  apply weak_integral_zero hi (trace_integrable hf hg)
  refine weak_congr .rfl (ae_of_all _ fun t => ?_) he
  simp only [productTrace,Pi.mul_apply,Pi.add_apply]
  ring

def oscillatorForm (V f v g w : ℝ → ℝ) (t : ℝ) :=
  1/2 * (v t * w t) + (t^2/8 - 1/4 + V t) * (f t * g t)

theorem oscillator_identity (V f v g w : ℝ → ℝ) (t : ℝ) :
    Gap.cross V (gauge f) (gauge v) (gauge g) (gauge w) t =
      oscillatorForm V (gauge f) (flatDerivative f v) (gauge g) (flatDerivative g w) t +
      1/4 * productTrace (gauge f) (flatDerivative f v) (gauge g) (flatDerivative g w) t := by
  unfold Gap.cross oscillatorForm productTrace flatDerivative
  ring

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.trace_integrable
#print axioms Manuscript.Sobolev.trace_zero
#print axioms Manuscript.Sobolev.oscillator_identity

