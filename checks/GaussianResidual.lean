import StableHeat.Linear.Envelope

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat hiding E
open Linear

/-- The ordinary differential expression (∂t − ∂xx/2). -/
def parabolic (u : SpaceTime) (t x : ℝ) : ℝ :=
  deriv (fun s => u s x) t - (1/2)*deriv (deriv (u t)) x

def zoom (b f : ℝ → ℝ) (t x : ℝ) := b t * f (x/√t)

/-- Explicit computation for every positive time, with no lower cutoff. -/
lemma zoom_residual {b f g h : ℝ → ℝ} {t z : ℝ}
    (ht : 0 < t) (hb : HasDerivAt b z t)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x) (x : ℝ) :
    parabolic (zoom b f) t x =
      z * f (x/√t) - b t / (2*t) * ((x/√t)*g (x/√t) + h (x/√t)) := by
  have hx (x : ℝ) := (hasDerivAt_id' x).div_const (√t)
  have e : deriv (zoom b f t) = fun y => b t * (g (y/√t) * (1/√t)) :=
    funext fun y => (((hf _).comp y (hx y)).const_mul _).deriv
  have e₂ : HasDerivAt (deriv (zoom b f t)) (b t * h (x/√t) / t) x := by
    rw [e]
    apply ((((hg _).comp x (hx x)).mul_const (1/√t)).const_mul _).congr_deriv
    field_simp
    rw [sq_sqrt ht.le]
    ring
  have et := hb.mul ((hf _).comp t (ClassicalHeat.divSqrtTime ht x))
  unfold parabolic
  rw [e₂.deriv]
  change deriv (b * (f ∘ fun s => x / √s)) t - _ = _
  rw [et.deriv]
  dsimp only [comp_apply]
  ring

variable {a d C t : ℝ}

def upperTrial (a d C : ℝ) := zoom (fun t => C*t^(-p a)) (E d)

lemma upperTrial_formula (ht : 0 < t) (a d C x : ℝ) :
    upperTrial a d C t x = C*t^(-p a)*exp (-d*x^2/t) := by
  unfold upperTrial zoom E
  rw [div_pow,sq_sqrt ht.le,← mul_div_assoc]

lemma gaussian_residual (ht : 0 < t) (a d C x : ℝ) :
    parabolic (upperTrial a d C) t x =
      upperTrial a d C t x / t * (-p a+d+(d-2*d^2)*x^2/t) := by
  unfold upperTrial
  rw [zoom_residual ht ((power_amplitude C (-p a)).diff t ht) (dE d) (ddE d)]
  dsimp only [zoom]
  have he : (x/√t)^2 = x^2/t := by rw [div_pow,sq_sqrt ht.le]
  rw [mul_div_assoc (d-2*d^2),← he]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.zoom_residual
#print axioms Manuscript.Details.upperTrial_formula
#print axioms Manuscript.Details.gaussian_residual

