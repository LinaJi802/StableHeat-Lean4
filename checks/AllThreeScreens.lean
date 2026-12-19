import checks.ScreenedTransport


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

open Manuscript.Sobolev
variable {φ : ℝ → ℝ}


theorem three_screen_limits (ha : a ∈ Ioo (1:ℝ) 2) (C₀ C₁ : ℝ) :
    ScreenLimit a (StableHeat.F a) ∧ ScreenLimit a (guardTest a C₁) ∧
      ScreenLimit a (carrier a (spatial a C₀)) := by
  obtain ⟨h₁,h₂,h₃⟩ := three_decays ha C₀ C₁
  have hf := (profile_all_orders ha).1
  have hb := Quadratic.bell_smooth.smooth
  refine ⟨screen_limit (h₁.toSmooth hf) h₁ a,screen_limit (h₂.toSmooth ?_) h₂ a,
    screen_limit (h₃.toSmooth ?_) h₃ a⟩
  · exact hb.add (contDiff_const.mul hf)
  rw [carrier_spatial ha]
  exact contDiff_const.mul hb

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.three_screen_limits

