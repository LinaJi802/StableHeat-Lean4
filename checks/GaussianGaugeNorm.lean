import checks.SquareRootDensity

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

lemma gauge_meas (hf : Measurable f) : Measurable (gauge f) :=
  root_smooth.continuous.measurable.mul hf
lemma ungauge_meas (hf : Measurable f) : Measurable (ungauge f) :=
  root_smooth.continuous.measurable.inv.mul hf

lemma gauge_product (f g : ℝ → ℝ) (t : ℝ) :
    gauge f t * gauge g t = Z * (weight t * (f t * g t)) := by
  rw [gauge,gauge,mul_mul_mul_comm,← sq,root_square]
  ring

lemma gauge_sq (f : ℝ → ℝ) (t : ℝ) :
    gauge f t ^ 2 = Z * (weight t * f t ^ 2) := by
  simpa only [sq] using gauge_product f f t

lemma gauge_mem_iff (hf : Measurable f) :
    MemLp (gauge f) 2 volume ↔ MemLp f 2 m := by
  rw [memLp_two_iff_integrable_sq (gauge_meas hf).aestronglyMeasurable,
    memLp_two_iff_integrable_sq hf.aestronglyMeasurable,gaussian_integrable]
  simp_rw [gauge_sq]
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr Z_pos.ne') _

lemma ungauge_mem_iff (hf : Measurable f) :
    MemLp (ungauge f) 2 m ↔ MemLp f 2 volume := by
  rw [← gauge_mem_iff (ungauge_meas hf),gauge_ungauge]

lemma gauge_inner (f g : ℝ → ℝ) :
    (∫ t, gauge f t * gauge g t) = ∫ t, f t * g t ∂m := by
  simp_rw [gauge_product]
  rw [integral_const_mul,gaussian_integral]

lemma gauge_norm (f : ℝ → ℝ) : (∫ t, gauge f t ^ 2) = normSq f := by
  simp only [normSq,sq,gauge_inner]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.gauge_mem_iff
#print axioms Manuscript.Sobolev.ungauge_mem_iff
#print axioms Manuscript.Sobolev.gauge_inner
#print axioms Manuscript.Sobolev.gauge_norm

