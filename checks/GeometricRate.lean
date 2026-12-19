import checks.UniformTrials

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Levy Cloud
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Selection Selection.Randomized
variable {U : Rule} {D : Mix.Bounds}

/-- The factor multiplying ∑ r^(B-a) in (4.24), with the manuscript's
power a written H.power so as to distinguish it from the stable index. -/
def pairConstant (a B K : ℝ) (H : Target) (D : Mix.Bounds) :=
  2 * pairRate H a (relax D) * (K * 2^B * (1/2:ℝ)^(-H.power))

lemma pairConstant_pos (a B) (hK : 0 < K) (H D) : 0 < pairConstant a B K H D :=
  mul_pos (mul_pos two_pos (pairRate_pos ..)) (by positivity)

theorem series_rate (a B K H D) :
    crossRate a B K H D = pairConstant a B K H D *
      (∑' i : ℕ, grid i^(B-H.power)) := by
  have h : Selection.series B H.power K =
      (K*2^B*(1/2:ℝ)^(-H.power)) * (∑' i : ℕ, grid i^(B-H.power)) := by
    rw [Selection.series,← tsum_mul_left]
    apply tsum_congr
    intro i
    have hg := grid_pos i
    rw [levelCost,show grid (i+1) = grid i*(1/2) by rw [Mix.grid_succ]; ring,
      mul_rpow hg.le (by norm_num),mul_rpow two_pos.le hg.le,sub_eq_add_neg,rpow_add hg]
    ring
  rw [crossRate,off,h,pairConstant]
  ring

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.pairConstant_pos
#print axioms StableHeat.Cut.Concentration.series_rate

