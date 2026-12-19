import checks.GapProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat
variable {a b : ℝ} {F₀ : ℝ → ℝ}

/-- Eigenvalues of (1/(a-1)-1/2) id - K, in the Gaussian form domain. -/
def shiftedModes (a : ℝ) (F₀ : ℝ → ℝ) : Set ℝ :=
  {b | ∃ g w, Sobolev g w ∧ 0 < (∫ x, g x ^ 2 ∂gaussianReal 0 1) ∧
    ∀ f v, Sobolev f v →
      (1/(a-1)-1/2) * (∫ x, f x * g x ∂gaussianReal 0 1) -
      (∫ x, 1/2 * (v x * w x) + potential a F₀ x * (f x * g x)
        ∂gaussianReal 0 1) = b * (∫ x, f x * g x ∂gaussianReal 0 1)}

theorem shifted_iff : b ∈ shiftedModes a F₀ ↔ gamma a - b ∈ eigenvalues a F₀ := by
  constructor
  · rintro ⟨g,w,hg,hp,he⟩
    refine ⟨g,w,hg,hp,fun f v hf => ?_⟩
    rw [sub_mul,gamma,power]
    linarith only [he f v hf]
  rintro ⟨g,w,hg,hp,he⟩
  refine ⟨g,w,hg,hp,fun f v hf => ?_⟩
  rw [he f v hf,sub_mul,gamma,power]
  ring

end Scales

end Manuscript

#print axioms Manuscript.Scales.shiftedModes
#print axioms Manuscript.Scales.shifted_iff

