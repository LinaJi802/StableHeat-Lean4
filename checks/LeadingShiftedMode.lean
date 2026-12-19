import checks.LowestWeakMode
import checks.ShiftedEigenvalues

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat
variable {a b : ℝ} {F₀ : ℝ → ℝ}

lemma gamma_rho (a : ℝ) : gamma a - -rho a = Λ a := by
  unfold gamma rho
  ring

/-- Lines 254–256. The leading eigenvalue of the linearized operator is
attained. The next distinct eigenvalue is -1/2. -/
theorem leading_shifted (ha : a ∈ Ioo (1:ℝ) 2) (hf : Profile a F₀) :
    IsGreatest (shiftedModes a F₀) (-rho a) ∧
    IsGreatest (shiftedModes a F₀ ∩ Iio (-rho a)) (-(1:ℝ)/2) := by
  obtain rfl := (Statement.isProfile_iff ha).mp hf
  have hl := least_weak ha
  have hn : IsLeast (eigenvalues a (StableHeat.F a) ∩ Ioi (Λ a)) (power a) := by
    rw [spectrum_eq,lambda_agrees ha]
    exact Gap.next_eigenvalue ha
  have he : gamma a - (-(1:ℝ)/2) = power a := by unfold gamma; ring
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [shifted_iff,gamma_rho]
    exact hl.1
  · intro b hb
    linarith only [hl.2 (shifted_iff.mp hb),gamma_rho a]
  · exact ⟨shifted_iff.mpr (he.symm ▸ hn.1.1),show -(1:ℝ)/2 < -rho a by
      linarith only [show Λ a < power a from hn.1.2,he,gamma_rho a]⟩
  rintro b ⟨hb,hb'⟩
  have hu := hn.2 ⟨shifted_iff.mp hb,show Λ a < gamma a - b by
    linarith only [show b < -rho a from hb',gamma_rho a]⟩
  linarith only [hu,he]

end Scales

end Manuscript

#print axioms Manuscript.Scales.gamma_rho
#print axioms Manuscript.Scales.leading_shifted

