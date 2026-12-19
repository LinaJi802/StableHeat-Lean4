import checks.RadiusCovariance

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

theorem radius_variance (hi : i ≤ J) :
    Var[(fun w => ∑ j ∈ Finset.range i, Rⱼ (j+1) w); Q] ≤ 15*i := by
  have hm : Integrable (fun w => ∑ j ∈ Finset.range i, Rⱼ (j+1) w) Q :=
    integrable_finsetSum _ fun j hj =>
      (radius_lp D₀ (show j+1 ≤ J from (Finset.mem_range.mp hj).trans_le hi)).integrable
        (by norm_num)
  rw [variance_eq_integral hm.aemeasurable,integral_finsetSum _ (fun j hj =>
    (radius_lp D₀ (show j+1 ≤ J from (Finset.mem_range.mp hj).trans_le hi)).integrable
      (by norm_num))]
  have he := ((D₀.array J).variance i hi).2
  rw [scatter,sq_sqrt (by norm_num)] at he
  norm_num at he
  refine le_trans (le_of_eq (integral_congr_ae ?_)) he
  have hr := ae_all_iff.mpr fun j => ae_all_iff.mpr fun (hj : j ≤ J) =>
    radius_deviation D₀ hj
  filter_upwards [hr] with w hw
  rw [← Finset.sum_sub_distrib,partialSum]
  congr 1
  exact Finset.sum_congr rfl fun j hj => hw (j+1) ((Finset.mem_range.mp hj).trans_le hi)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.radius_variance

