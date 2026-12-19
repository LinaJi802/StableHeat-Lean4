import checks.LeakViaFraction


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

theorem no_extra_jump (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2) (hv : Data V)
    (hw : Data W) (D r : ℝ) :
    Integrable (hJump a 0 D V W f g) (marks a) ∧
      hDrift a 0 D r V W f g = 0 := by
  obtain ⟨h₁,e₁⟩ := levy_int S ha hv
  obtain ⟨h₂,e₂⟩ := levy_int S ha hw
  unfold regular at h₁ h₂
  have he : hJump a 0 D V W f g = field a W f g levyTest - field a V f g levyTest := by
    rw [hJump_eq]
    ext
    simp
  rw [he,hDrift,he,integral_sub' h₂ h₁,e₁,e₂,U,U]
  exact ⟨h₂.sub h₁,by ring⟩

theorem reverse_theta (hr : h < T-s) (hh : 0 < h) :
    HasDerivAt (fun z => log ((T-z)/h)) (-1/(T-s)) s := by
  have hp := hh.trans hr
  have he := (((hasDerivAt_id' s).const_sub T).div_const h).log (div_ne_zero hp.ne' hh.ne')
  exact he.congr_deriv (by field_simp)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.no_extra_jump
#print axioms StableHeat.Growth.Sampling.reverse_theta

