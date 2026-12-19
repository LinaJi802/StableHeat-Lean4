import checks.GraphSpatialMoment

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

lemma smooth_product {c d : ℝ → ℝ} (hc : ∀ t, HasDerivAt c (d t) t)
    (hd : Continuous d) (hf : LocallyIntegrable f volume)
    (hv : LocallyIntegrable v volume) (hw : Weak f v) :
    Weak (fun t => c t * f t) (fun t => d t * f t + c t * v t) := by
  have ha := ac_C1 hc hd
  exact weak_product ha.continuous.locallyIntegrable hd.locallyIntegrable
    (weak_of_ac ha (ae_of_all _ hc)) hf hv hw

def flatDerivative (f v : ℝ → ℝ) (t : ℝ) := gauge v t - t/2 * gauge f t
def liftedDerivative (f v : ℝ → ℝ) (t : ℝ) := ungauge v t + t/2 * ungauge f t

theorem gauge_weak (hf : H1 f v) : Weak (gauge f) (flatDerivative f v) := by
  have he := smooth_product root_deriv
    ((continuous_id'.div_const 2).neg.mul root_smooth.continuous)
    (local_of_mem hf.f_mem) (local_of_mem hf.v_mem) hf.weak
  refine weak_congr .rfl (ae_of_all _ fun t => ?_) he
  unfold flatDerivative gauge
  ring

theorem ungauge_weak (hf : LocallyIntegrable f volume) (hv : LocallyIntegrable v volume)
    (hw : Weak f v) : Weak (ungauge f) (liftedDerivative f v) := by
  have he := smooth_product inv_root_deriv
    ((continuous_id'.div_const 2).mul (root_smooth.continuous.inv₀ (fun t => (root_pos t).ne')))
    hf hv hw
  refine weak_congr .rfl (ae_of_all _ fun t => ?_) he
  unfold liftedDerivative ungauge
  ring

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.smooth_product
#print axioms Manuscript.Sobolev.flatDerivative
#print axioms Manuscript.Sobolev.liftedDerivative
#print axioms Manuscript.Sobolev.gauge_weak
#print axioms Manuscript.Sobolev.ungauge_weak

