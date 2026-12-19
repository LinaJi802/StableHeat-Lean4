import checks.DensityStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales

open scoped ContDiff in
def Sobolev (g w : ℝ → ℝ) : Prop :=
  MemLp g 2 (gaussianReal 0 1) ∧ MemLp w 2 (gaussianReal 0 1) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, deriv φ x * g x) = -(∫ x, φ x * w x)

def eigenvalues (a : ℝ) (F : ℝ → ℝ) : Set ℝ :=
  {b | ∃ g w, Sobolev g w ∧ 0 < (∫ x, g x ^ 2 ∂gaussianReal 0 1) ∧
    ∀ f v, Sobolev f v → (∫ x, 1/2 * (v x * w x) + potential a F x * (f x * g x)
      ∂gaussianReal 0 1) = b * (∫ x, f x * g x ∂gaussianReal 0 1)}

def gap (a : ℝ) := power a - Λ a
def omega (a : ℝ) := min (min 1 ((a-1)*rho a)) (gap a) / 6

/-- The exponent uses the actual next weak eigenvalue of the Gaussian form. -/
def SharpGap (a : ℝ) : Prop :=
  (∃ F, Profile a F ∧ IsLeast (eigenvalues a F ∩ Ioi (Λ a)) (power a)) ∧
    gap a ∈ Ioo (0:ℝ) (1/2) ∧ 0 < omega a

end Scales

end Manuscript

#print axioms Manuscript.Scales.eigenvalues
#print axioms Manuscript.Scales.SharpGap

