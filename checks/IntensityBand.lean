import StableHeat.Levy.Dilation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import StableHeat.Gain


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def unitPrice (a : ℝ) := cAlpha a / a * (1-2^(-a))
def bandRange (c : ℝ) := Ioc (1/c) (2/c)

lemma unitPrice_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < unitPrice a := by
  have hp := zero_lt_one.trans ha.1
  have hx : (2:ℝ)^(-a) < 1 := by
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) hp)
  exact mul_pos (div_pos (Levy.c_pos ha) hp) (sub_pos.mpr hx)

lemma bandRange_iff (hc : 0 < c) : z ∈ bandRange c ↔ 1 < c*z ∧ c*z ≤ 2 := by
  rw [bandRange,mem_Ioc,div_lt_iff₀' hc,le_div_iff₀' hc]

lemma tail_mass (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 < v) :
    (nu a).real (Ioi v) = cAlpha a * v^(-a) / a ∧ nu a (Ioi v) < ∞ := by
  have he := Levy.tail ha hv
  rw [setIntegral_const,smul_eq_mul,mul_one] at he
  refine ⟨he,(ENNReal.toReal_pos_iff.mp ?_).2⟩
  rw [← measureReal_def,he]
  exact div_pos (mul_pos (Levy.c_pos ha) (rpow_pos_of_pos hv _)) (zero_lt_one.trans ha.1)

lemma bandRange_mass (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    (nu a).real (bandRange c) = unitPrice a * c^a ∧ nu a (bandRange c) < ∞ := by
  have h₁ := tail_mass ha (div_pos one_pos hc)
  have h₂ := tail_mass ha (div_pos two_pos hc)
  have he : 1/c ≤ 2/c := by gcongr; norm_num
  refine ⟨?_,(measure_mono Ioc_subset_Ioi_self).trans_lt h₁.2⟩
  rw [bandRange,← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi he) measurableSet_Ioi h₁.2.ne,
    h₁.1,h₂.1,div_rpow zero_le_one hc.le,div_rpow zero_le_two hc.le,one_rpow,
    rpow_neg hc.le,unitPrice]
  simp only [div_inv_eq_mul]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.unitPrice_pos
#print axioms StableHeat.Growth.Sampling.bandRange_iff
#print axioms StableHeat.Growth.Sampling.tail_mass
#print axioms StableHeat.Growth.Sampling.bandRange_mass

