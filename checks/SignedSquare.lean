import checks.HilbertIsometry

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}

def signSquare (x : ℝ) := x*|x|
def signRoot (x : ℝ) := √x - √(-x)

lemma signRoot_cont : Continuous signRoot := by unfold signRoot; fun_prop

lemma signSquare_cont : Continuous signSquare := by unfold signSquare; fun_prop

@[simp] lemma signRoot_zero : signRoot 0 = 0 := by simp [signRoot]

@[simp] lemma square_root_exact (x : ℝ) : signSquare (signRoot x) = x := by
  rcases le_total 0 x with hx|hx
  · rw [signRoot,sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx),sub_zero,signSquare,
      abs_of_nonneg (sqrt_nonneg _),← pow_two,sq_sqrt hx]
  · rw [signRoot,sqrt_eq_zero_of_nonpos hx,zero_sub,signSquare,abs_neg,
      abs_of_nonneg (sqrt_nonneg _),neg_mul,← pow_two,sq_sqrt (neg_nonneg.mpr hx),neg_neg]

lemma square_distance (x y : ℝ) : (x-y)^2 ≤ 2*|signSquare x - signSquare y| := by
  unfold signSquare
  have h₁ := le_abs_self (x*|x| - y*|y|)
  have h₂ := neg_le_abs (x*|x| - y*|y|)
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    (first | rw [abs_of_nonneg hx] at h₁ h₂ ⊢ | rw [abs_of_nonpos hx] at h₁ h₂ ⊢) <;>
    (first | rw [abs_of_nonneg hy] at h₁ h₂ ⊢ | rw [abs_of_nonpos hy] at h₁ h₂ ⊢) <;>
    rcases le_total x y with h|h <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]

lemma root_error (x y : ℝ) : (x-signRoot y)^2 ≤ 2*|signSquare x-y| := by
  simpa only [square_root_exact] using square_distance x (signRoot y)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.signRoot_cont
#print axioms Manuscript.Mesh.signSquare_cont
#print axioms Manuscript.Mesh.signRoot_zero
#print axioms Manuscript.Mesh.square_root_exact
#print axioms Manuscript.Mesh.square_distance
#print axioms Manuscript.Mesh.root_error

