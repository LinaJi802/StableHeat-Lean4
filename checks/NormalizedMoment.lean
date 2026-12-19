import checks.OrderedStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Ordered
open StableHeat

theorem moment_bound {μ η : State} {z R : ℝ} (hz : 0 < z) (hR : 0 < R)
    (hm : (∫⁻ y, ENNReal.ofReal (y^2) ∂normalized μ η z) ≤ ENNReal.ofReal R) :
    Integrable (fun y => y^2) ((μ : Measure ℝ) - (η : Measure ℝ)) ∧
      (∫ y, y^2 ∂((μ : Measure ℝ) - (η : Measure ℝ))) / z ≤ R := by
  let ν := (μ : Measure ℝ) - (η : Measure ℝ)
  have hn : 0 ≤ᵐ[ν] fun y => y ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hf : Measurable (fun y : ℝ => y^2) := by fun_prop
  have hp : 0 < ENNReal.ofReal (1/z) := ENNReal.ofReal_pos.mpr (by positivity)
  rw [normalized,lintegral_smul_measure,smul_eq_mul] at hm
  have hi : (∫⁻ y, ENNReal.ofReal (y^2) ∂ν) < ∞ := by
    by_contra! h
    rw [top_le_iff.mp h,ENNReal.mul_top hp.ne'] at hm
    exact (not_le.mpr ENNReal.ofReal_lt_top) hm
  refine ⟨⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr hi⟩,?_⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/z),
    ENNReal.toReal_ofReal hR.le,one_div,← div_eq_inv_mul] at hh
  rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable]
  exact hh

end Ordered

end Manuscript

#print axioms Manuscript.Ordered.moment_bound

