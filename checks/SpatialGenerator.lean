import checks.ClockBarrier
import checks.QuotientDrift

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem profile_ratio_chain (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (y : ℝ) :
    let A := spatial a C
    let B := carrier a A
    genF a A y / A y =
      (move a B y - damp a y * B y) / B y ∧
    (move a B y - damp a y * B y) / B y = p a-damp a y-1/4-y^2/8 := by
  have hf := (spectral.1 a ha).positive y
  have hs : 0 < spatial a C y := div_pos (mul_pos hc (exp_pos _)) hf
  dsimp only
  rw [conjugate ha (spatial_smooth ha C),carrier,spatial_gen ha]
  constructor <;> field_simp <;> ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.profile_ratio_chain

