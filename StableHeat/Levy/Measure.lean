import StableHeat.Rates
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Stable branching measure on the positive half line

The extension to the whole real line by zero makes the product space
of times, positions and marks a product of three copies of ℝ.
-/
noncomputable section
namespace StableHeat
open Set Real Filter MeasureTheory
open scoped ENNReal

def cAlpha (a : ℝ) := a * (a-1) / Gamma (2-a)

def nu (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity fun z => ENNReal.ofReal (cAlpha a * z^(-1-a))

instance (a : ℝ) : SigmaFinite (nu a) := by unfold nu; infer_instance

namespace Levy
variable {a v : ℝ}

lemma c_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < cAlpha a :=
  div_pos (mul_pos (zero_lt_one.trans ha.1) (sub_pos.mpr ha.1))
    (Gamma_pos_of_pos (sub_pos.mpr ha.2))

theorem ae_pos (a : ℝ) : ∀ᵐ z ∂nu a, 0 < z :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma integral_nu (ha : a ∈ Ioo (1:ℝ) 2) (f : ℝ → ℝ) :
    ∫ z, f z ∂nu a = cAlpha a * ∫ z in Ioi (0:ℝ), z^(-1-a)*f z := by
  rw [nu,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (c_pos ha).le (rpow_nonneg (le_of_lt hz) _)),
    smul_eq_mul,mul_assoc]

lemma integral_Ioi (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 < v) (f : ℝ → ℝ) :
    ∫ z in Ioi v, f z ∂nu a = cAlpha a * ∫ z in Ioi v, z^(-1-a)*f z := by
  rw [← integral_indicator measurableSet_Ioi,integral_nu ha,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi]
  apply congrArg (cAlpha a * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : v < z
    · simp only [indicator_of_mem (show z ∈ Ioi (0:ℝ) from hv.trans hz),
        indicator_of_mem (show z ∈ Ioi v from hz)]
    · simp [indicator_apply,hz]

lemma integral_Ioc (ha : a ∈ Ioo (1:ℝ) 2) (_hv : 0 < v) (f : ℝ → ℝ) :
    ∫ z in Ioc 0 v, f z ∂nu a = cAlpha a * ∫ z in Ioc (0:ℝ) v, z^(-1-a)*f z := by
  rw [← integral_indicator measurableSet_Ioc,integral_nu ha,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  apply congrArg (cAlpha a * ·)
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : z ∈ Ioc 0 v
    · simp only [indicator_of_mem (show z ∈ Ioi (0:ℝ) from hz.1),indicator_of_mem hz]
    · simp only [indicator_apply]; split_ifs <;> simp_all

lemma power_Ioc {r : ℝ} (hr : -1 < r) (hv : 0 ≤ v) :
    (∫ x in Ioc 0 v, x^r) = v^(r+1)/(r+1) := by
  rw [← intervalIntegral.integral_of_le hv,integral_rpow (.inl hr),
    zero_rpow (by linarith : r+1 ≠ 0),sub_zero]

theorem tail (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 < v) :
    (∫ _ in Ioi v, (1:ℝ) ∂nu a) = cAlpha a * v^(-a) / a := by
  rw [integral_Ioi ha hv]
  simp only [mul_one]
  rw [integral_Ioi_rpow_of_lt (by linarith [ha.1]) hv,show -1-a+1 = -a by ring]
  ring

theorem large (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 < v) :
    (∫ z in Ioi v, z ∂nu a) = cAlpha a * v^(1-a) / (a-1) := by
  rw [integral_Ioi ha hv]
  have e : (∫ z in Ioi v, z^(-1-a)*z) = ∫ z in Ioi v, z^(-a) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [← rpow_add_one (hv.trans hz).ne',show -1-a+1 = -a by ring]
  rw [e,integral_Ioi_rpow_of_lt (by linarith [ha.1]) hv,
    show -a+1 = 1-a by ring,show (1-a) = -(a-1) by ring,neg_div_neg_eq]
  ring

theorem small (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 < v) :
    (∫ z in Ioc 0 v, z^2 ∂nu a) = cAlpha a * v^(2-a) / (2-a) := by
  rw [integral_Ioc ha hv]
  have e : (∫ z in Ioc (0:ℝ) v, z^(-1-a)*z^2) = ∫ z in Ioc (0:ℝ) v, z^(1-a) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    rw [← rpow_add_natCast hz.1.ne',show -1-a+(↑(2:ℕ):ℝ) = 1-a by push_cast; ring]
  rw [e,power_Ioc (by linarith [ha.2]) hv.le,show 1-a+1 = 2-a by ring,mul_div_assoc]

end Levy
end StableHeat
