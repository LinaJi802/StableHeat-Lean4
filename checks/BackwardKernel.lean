import checks.DensityGaussianDecay

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

variable {f df ddf V₀ : ℝ → ℝ} {T s : ℝ}

lemma kernel_gradient (hd : ∀ z, HasDerivAt f (df z) z) (l h x y : ℝ) :
    HasDerivAt (Geometric.kernel l h x f)
      (h^(-l) * (df ((y-x)/√h)*(1/√h))) y :=
  ((hd _).comp y (((hasDerivAt_id' y).sub_const x).div_const (√h))).const_mul _

lemma kernel_laplacian (hd : ∀ z, HasDerivAt f (df z) z)
    (he : ∀ z, HasDerivAt df (ddf z) z) (l : ℝ) {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    deriv (deriv (Geometric.kernel l h x f)) y = h^(-l) * ddf ((y-x)/√h) / h := by
  rw [show deriv (Geometric.kernel l h x f) =
      fun z => h^(-l) * (df ((z-x)/√h)*(1/√h)) from
      funext fun z => (kernel_gradient hd l h x z).deriv]
  apply HasDerivAt.deriv
  apply ((((he _).comp y (((hasDerivAt_id' y).sub_const x).div_const (√h))).mul_const
    (1/√h)).const_mul _).congr_deriv
  field_simp
  rw [sq_sqrt hh.le]
  ring

theorem backward_kernel (l : ℝ) (hd : ∀ z, HasDerivAt f (df z) z)
    (he : ∀ z, HasDerivAt df (ddf z) z)
    (ho : ∀ z, z*df z + ddf z = 2*(V₀ z-l)*f z)
    (hs : s < T) (x y : ℝ) :
    let k := fun r => Geometric.kernel l (T-r) x f
    deriv (fun r => k r y) s + 1/2*deriv (deriv (k s)) y =
      V₀ ((y-x)/√(T-s))/(T-s)*k s y := by
  have hh := sub_pos.mpr hs
  have hb : HasDerivAt (fun r : ℝ => r^(-l))
      ((T-s)^(-l)*(-l/(T-s))) (T-s) := by
    simpa only [one_mul] using! (power_amplitude 1 (-l)).diff (T-s) hh
  have ht := (hb.mul ((hd _).comp _ (ClassicalHeat.divSqrtTime hh (y-x)))).comp
    s ((hasDerivAt_id' s).const_sub T)
  dsimp only
  rw [kernel_laplacian hd he l hh x y]
  have hv : deriv (fun r => Geometric.kernel l (T-r) x f y) s =
      (((T-s)^(-l)*(-l/(T-s)))*f ((y-x)/√(T-s)) +
      (T-s)^(-l)*(df ((y-x)/√(T-s))*(-(1/(2*(T-s)))*((y-x)/√(T-s)))))*(-1) :=
    ht.deriv
  rw [hv,kernel,shape]
  let z := (y-x)/√(T-s)
  rw [show ddf ((y-x)/√(T-s)) = 2*(V₀ z-l)*f z - z*df z from
    eq_sub_of_add_eq' (ho z)]
  rw [← div_div (1:ℝ) 2 (T-s)]
  dsimp only [z]
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_gradient
#print axioms Manuscript.Details.kernel_laplacian
#print axioms Manuscript.Details.backward_kernel

