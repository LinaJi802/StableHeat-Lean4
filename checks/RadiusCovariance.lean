import checks.RadiusMoments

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

open ProbabilityTheory

theorem radius_cov (hji : j ≤ i) (hi : i ≤ J) :
    cov[Rⱼ i, Rⱼ j; Q] = (2:ℝ)^((j:ℝ)-i) * Var[Rⱼ i; Q] := by
  have hj := hji.trans hi
  rw [ProbabilityTheory.covariance,variance_eq_integral (radius_lp D₀ hi).aemeasurable,
    ← grid_quotient]
  let Z := deviation Q ℱ X Y ξ
  have he : (∫ w, (Rⱼ i w - Q[Rⱼ i]) * (Rⱼ j w - Q[Rⱼ j]) ∂Q) =
      (grid i)⁻¹ * (grid j)⁻¹ *
        ∫ w, Z (epoch J i) w * Z (epoch J j) w ∂Q := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [radius_deviation D₀ hi,radius_deviation D₀ hj] with w hw hv
    rw [hw,hv]
    unfold Z
    ring
  unfold Z at he
  rw [he,D₀.cross2 (epoch_nn hi) (epoch_anti J hji) (epoch_mem hj).2,
    ← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [radius_deviation D₀ hi] with w hw
  rw [hw]
  have hv := grid_pos i
  have hu := grid_pos j
  field_simp

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.radius_cov

