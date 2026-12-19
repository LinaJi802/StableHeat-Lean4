import checks.KernelNorm
import StableHeat.Levy.Measure

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat

variable {a η L s : ℝ}

def heatIntegral (a η s : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 s, ∫⁻ y, ENNReal.ofReal (K (r+η) y ^ a)

def lossConstant (a : ℝ) := normFactor a / ((3-a)/2)

lemma heat_integral (ha : a ∈ Ioo (1:ℝ) 2) (hη : 0 < η) (hs : 0 ≤ s) :
    heatIntegral a η s ≤ ENNReal.ofReal (lossConstant a*s^((3-a)/2)) := by
  have ha' := zero_lt_one.trans ha.1
  have hn := normFactor_pos ha'
  have hr : -1 < (1-a)/2 := by linarith [ha.2]
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp
    (intervalIntegral.intervalIntegrable_rpow' hr)
  calc
    _ ≤ ∫⁻ r in Ioc 0 s, ENNReal.ofReal (normFactor a * r^((1-a)/2)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
      rw [kernel_norm ha' (add_pos h.1 hη)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos h.1 (le_add_of_nonneg_right hη.le)
          (by linarith [ha.1] : (1-a)/2 ≤ 0)) hn.le)
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (normFactor a))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r h => mul_nonneg hn.le (rpow_nonneg h.1.le _)),
        integral_const_mul, Levy.power_Ioc hr hs,show (1-a)/2 + 1 = (3-a)/2 by ring]
      unfold lossConstant
      congr 1
      ring

/-- Original two inequalities at lines 557–561. The constant is
positive and depends only on the branching exponent. -/
theorem point_loss (ha : a ∈ Ioo (1:ℝ) 2) (hη : 0 < η) (hL : 0 ≤ L) (hs : 0 ≤ s) :
    let M := ENNReal.ofReal (L^a)*heatIntegral a η s
    0 < lossConstant a ∧
    (∫⁻ x, ENNReal.ofReal |L*K (s+η) x - functionV a (point L η) s x|) ≤ M ∧
    M ≤ ENNReal.ofReal (lossConstant a * L^a * s^((3-a)/2)) := by
  have ha' := zero_lt_one.trans ha.1
  have d := point_data hL hη
  have h₀ : 0 < lossConstant a :=
    div_pos (normFactor_pos ha') (by linarith [ha.2])
  refine ⟨h₀,?_,?_⟩
  · simp_rw [← point_at hη hs]
    apply (loss_le d ha s).trans
    unfold heatIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    dsimp only
    rw [← ENNReal.ofReal_mul (rpow_nonneg hL _),
      ← mul_rpow hL (K_pos (add_pos hr.1 hη) y).le, ← point_at hη hr.1.le]
    exact ENNReal.ofReal_le_ofReal <| rpow_le_rpow ((d.sol ha r).nn y) (d.le ha _ _) ha'.le
  · rw [mul_comm (lossConstant a),mul_assoc, ENNReal.ofReal_mul (rpow_nonneg hL _)]
    exact mul_le_mul_right (heat_integral ha hη hs) _

end Details

end Manuscript

#print axioms Manuscript.Details.heat_integral
#print axioms Manuscript.Details.point_loss

