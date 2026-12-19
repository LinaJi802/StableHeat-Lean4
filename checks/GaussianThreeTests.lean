import checks.DecayStability


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma profile_decays (ha : a ∈ Ioo (1:ℝ) 2) : decaysTwo (StableHeat.F a) := by
  obtain ⟨C,hC,h⟩ := Manuscript.Details.local_gaussian_derivatives ha (d := 1/4) (by
    constructor <;> norm_num)
  have hp := one_lt_p ha
  refine ⟨(spectral.1 a ha).smooth,(4+2*p a)*C*8,by positivity,fun x => ?_⟩
  have h₁ : |x| ≤ 1+x^2 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)])
  have h₂ : 1+|x|+(2*(p a+1)+x^2) ≤ (4+2*p a)*(1+x^2) := by
    nlinarith [mul_le_mul_of_nonneg_right hp.le (sq_nonneg x)]
  obtain ⟨hf,hf',hf''⟩ := h.self_of_nhds x
  have hE := exp_pos (-(1/4)*x^2)
  refine (add_le_add (add_le_add hf hf') hf'').trans ?_
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_pos hC hE).le
  have h₄ := mul_le_mul_of_nonneg_left (absorb_square x) (by positivity : 0 ≤ (4+2*p a)*C)
  rw [show -(1/4)*x^2 = -(x^2)/4 by ring] at h₃ ⊢
  linarith only [h₃,h₄]

theorem three_decays (ha : a ∈ Ioo (1:ℝ) 2) (C₀ C₁ : ℝ) :
    decaysTwo (StableHeat.F a) ∧ decaysTwo (guardTest a C₁) ∧
      decaysTwo (carrier a (spatial a C₀)) := by
  rw [carrier_spatial ha]
  exact ⟨profile_decays ha,bell_decays.add ((profile_decays ha).scale C₁),
    bell_decays.scale C₀⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.profile_decays
#print axioms StableHeat.Growth.Sampling.three_decays

