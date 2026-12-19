import checks.ScreenAllPrefixes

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



lemma grid_quotient (i j : ℕ) : grid i / grid j = (2:ℝ)^((j:ℝ)-i) := by
  rw [rpow_sub (by norm_num : (0:ℝ) < 2),rpow_natCast,rpow_natCast]
  simp [Mix.grid,div_eq_mul_inv,mul_comm]

omit m in
lemma radius_formula (X Y : Path Ω) (ξ : ℝ) (J j : ℕ) (w) :
    radiusRatio X Y ξ J j w = (grid j)⁻¹ *
      ∫ y, (y-ξ)^2 ∂excessLaw (X (epoch J j) w) (Y (epoch J j) w) := by
  rw [radiusRatio,moment2,normalized_eq,integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) (by fun_prop)]
  rfl

variable [IsProbabilityMeasure Q] (D₀ : PinnedLaw Q ℱ X Y ξ)
local notation "Rⱼ" => radiusRatio X Y ξ J
include D₀

omit [IsProbabilityMeasure Q] in
theorem radius_cond (hji : j ≤ i) (hi : i ≤ J) :
    Q[Rⱼ j | ℱ (epoch J i)] =ᵐ[Q] fun w =>
      (2:ℝ)^((j:ℝ)-i) * Rⱼ i w + (epoch J j-epoch J i)/grid j := by
  have hs := epoch_nn hi
  have ht := (epoch_mem (hji.trans hi)).2
  have he := D₀.transport2 hs (epoch_anti J hji) ht
  refine (condExp_smul (grid j)⁻¹ (moment2 X Y ξ (epoch J j)) (ℱ (epoch J i))).trans ?_
  filter_upwards [he] with w hw
  rw [Pi.smul_apply,smul_eq_mul,hw,← grid_quotient,radiusRatio]
  have hu := grid_pos i
  have hv := grid_pos j
  field_simp

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.grid_quotient
#print axioms StableHeat.Growth.Dyadic.radius_formula
#print axioms StableHeat.Growth.Dyadic.radius_cond

