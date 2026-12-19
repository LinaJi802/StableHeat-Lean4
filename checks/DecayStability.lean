import checks.TestsDecay


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

lemma decaysTwo.scale (hf : decaysTwo f) (c : ℝ) : decaysTwo (fun x => c * f x) := by
  obtain ⟨h,C,hC,h₁⟩ := hf
  have h₀ := h.differentiable (by norm_num)
  have h₂ := (h.deriv' (n := 1)).differentiable (by norm_num)
  have h' : deriv (fun x => c * f x) = fun x => c * deriv f x := by
    funext x; exact ((h₀ x).hasDerivAt.const_mul c).deriv
  refine ⟨contDiff_const.mul h,(|c| + 1)*C,by positivity,fun x => ?_⟩
  rw [h',((h₂ x).hasDerivAt.const_mul c).deriv,abs_mul,abs_mul,abs_mul,
    ← mul_add,← mul_add,mul_assoc]
  exact mul_le_mul (by linarith) (h₁ x) (by positivity) (by positivity)

lemma decaysTwo.add (hf : decaysTwo f) (hg : decaysTwo g) :
    decaysTwo (fun x => f x + g x) := by
  obtain ⟨h,C,hC,h₁⟩ := hf
  obtain ⟨k,D,hD,k₁⟩ := hg
  have h₀ := h.differentiable (by norm_num)
  have k₀ := k.differentiable (by norm_num)
  have h₂ := (h.deriv' (n := 1)).differentiable (by norm_num)
  have k₂ := (k.deriv' (n := 1)).differentiable (by norm_num)
  have h' : deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x := by
    funext x; exact ((h₀ x).hasDerivAt.add (k₀ x).hasDerivAt).deriv
  refine ⟨h.add k,C+D,by positivity,fun x => ?_⟩
  rw [h',show deriv (fun x => deriv f x + deriv g x) x =
    deriv (deriv f) x + deriv (deriv g) x from ((h₂ x).hasDerivAt.add (k₂ x).hasDerivAt).deriv,add_mul]
  linarith only [h₁ x,k₁ x,abs_add_le (f x) (g x),
    abs_add_le (deriv f x) (deriv g x),abs_add_le (deriv (deriv f) x) (deriv (deriv g) x)]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.decaysTwo.scale
#print axioms StableHeat.Growth.Sampling.decaysTwo.add

