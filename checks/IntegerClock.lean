import checks.SmallGap

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

/-- A right inverse for the rounded square of the logarithmic clock. -/
def depthScale (n : ℕ) := exp (-√(n:ℝ))

lemma depthScale_lim : Tendsto depthScale atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n => exp_pos _)⟩
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

lemma depth_ell (n : ℕ) : ell (depthScale n) = √(n:ℝ) := by
  rw [ell,depthScale,one_div,Real.log_inv,Real.log_exp,neg_neg]

lemma depth_steps (n : ℕ) : nSteps (depthScale n) = n := by
  rw [nSteps,depth_ell,Real.sq_sqrt (Nat.cast_nonneg n)]
  simp

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.depthScale_lim
#print axioms StableHeat.Growth.Sampling.depth_ell
#print axioms StableHeat.Growth.Sampling.depth_steps

