import checks.SeparateBoundaries
import checks.GapBounds
import checks.SmallGap
import checks.StoppedRates


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma boundary_decay (a R D : ℝ) :
    Tendsto (fun h => (1024/9)/ell h) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) ∧
    Tendsto (fun h => exp (-ell h/10)/Laplace.floorGap a R D +
      (2000*bracketConstant a)/ell h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine ⟨ell_top.const_div_atTop _,?_⟩
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ell_top.atTop_div_const (by norm_num : (0:ℝ) < 10))).div_const (Laplace.floorGap a R D)
  have hs := ell_top.const_div_atTop (2000*bracketConstant a)
  simpa only [Function.comp_def,zero_div,add_zero,neg_div] using ht.add hs

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.boundary_decay

