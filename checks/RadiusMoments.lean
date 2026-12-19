import checks.RadiusConditional
import Mathlib.Probability.Moments.Covariance

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}


variable [IsProbabilityMeasure Q] (D₀ : PinnedLaw Q ℱ X Y ξ)
local notation "Rⱼ" => radiusRatio X Y ξ J
include D₀

omit [IsProbabilityMeasure Q] in
lemma radius_lp (hi : i ≤ J) : MemLp (Rⱼ i) 2 Q := by
  obtain ⟨hu,_,hv,_⟩ := D₀.moments (epoch_mem hi)
  exact ((memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr hv).const_mul _

omit [IsProbabilityMeasure Q] in
lemma radius_mean (hi : i ≤ J) : (∫ w, Rⱼ i w ∂Q) = (grid i)⁻¹ * epoch J i := by
  unfold radiusRatio
  rw [integral_const_mul,(D₀.moments (epoch_mem hi)).2.1]

omit [IsProbabilityMeasure Q] in
lemma radius_moments (hi : i ≤ J) :
    (∫ w, Rⱼ i w ∂Q) ≤ 1 ∧
    (∫ w, Rⱼ i w ^ 2 ∂Q) ≤ ((grid i)⁻¹)^2 *
      (positiveHeat (epoch J i) (fourthMark ξ) ξ).toReal ∧
    ((grid i)⁻¹)^2 * (positiveHeat (epoch J i) (fourthMark ξ) ξ).toReal ≤ 3 := by
  have hp := grid_pos i
  have ht := epoch_nn hi
  have hb := epoch_le J i
  rw [radius_mean D₀ hi,heat_fourth ht,ENNReal.toReal_ofReal (by positivity)]
  refine ⟨(inv_mul_le_iff₀ hp).mpr (by simpa using hb),?_,?_⟩
  · simp only [radiusRatio,mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (D₀.moments (epoch_mem hi)).2.2.2 (sq_nonneg _)
  field_simp
  nlinarith only [pow_le_pow_left₀ ht hb 2]

lemma radius_deviation (hi : i ≤ J) :
    ∀ᵐ w ∂Q, Rⱼ i w - (∫ z, Rⱼ i z ∂Q) =
      (grid i)⁻¹ * deviation Q ℱ X Y ξ (epoch J i) w := by
  rw [radius_mean D₀ hi]
  filter_upwards [D₀.deviation_eq (epoch_mem hi)] with w hw
  rw [radiusRatio,hw,mul_sub]

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.radius_lp
#print axioms StableHeat.Growth.Dyadic.radius_mean
#print axioms StableHeat.Growth.Dyadic.radius_moments
#print axioms StableHeat.Growth.Dyadic.radius_deviation

