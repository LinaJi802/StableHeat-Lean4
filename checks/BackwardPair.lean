import checks.BackwardKernel

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}
open Shooting
variable {T s : ℝ}

/-- Lines 1136–1139. -/
theorem kernel_pair (E : Geometric.Ground a) (h x y : ℝ) :
    Geometric.kernel (p a) h x (F a) y = h^(-(1/(a-1)))*F a ((y-x)/√h) ∧
    Geometric.kernel (Lambda a+1/2) h x (G E) y =
      h^(-Lambda a-1/2)*G E ((y-x)/√h) := by
  refine ⟨rfl,?_⟩
  rw [show -Lambda a-1/2 = -(Lambda a+1/2) by ring]
  rfl

theorem backward_pair (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a)
    (hs : s < T) (x y : ℝ) :
    let v := fun r => Geometric.kernel (p a) (T-r) x (F a)
    let w := fun r => Geometric.kernel (Lambda a+1/2) (T-r) x (G E)
    deriv (fun r => v r y) s + 1/2*deriv (deriv (v s)) y = (v s y)^a ∧
    deriv (fun r => w r y) s + 1/2*deriv (deriv (w s)) y =
      a*(v s y)^(a-1)*w s y := by
  intro v w
  have hh := sub_pos.mpr hs
  constructor
  · unfold v
    rw [F_eq ha]
    obtain ⟨S,hS⟩ := (canonical a ha).stationary (canonical_even ha)
    rw [backward_kernel _ S.df S.dd hS hs]
    exact (power_factor ha.1 hh ((canonical a ha).pos ((y-x)/√(T-s)))).symm
  · have he (z) : HasDerivAt (deriv (G E))
        (fluxD E z-G E z-z*deriv (G E) z) z :=
      (density_derivatives ha E z).2
    have hd (z) : HasDerivAt (G E) (deriv (G E) z) z :=
      (derivative_G ha E z).differentiableAt.hasDerivAt
    have ho (z) : z*deriv (G E) z + (fluxD E z-G E z-z*deriv (G E) z) =
        2*(W a z-(Lambda a+1/2))*G E z := by
      unfold fluxD
      ring
    unfold w
    rw [backward_kernel _ hd he ho hs]
    change _ = a*((T-s)^(-p a)*F a ((y-x)/√(T-s)))^(a-1)*_
    rw [factor_power ha.1 hh ((spectral.1 a ha).positive _).le,W]
    ring

end Details

end Manuscript

#print axioms Manuscript.Details.kernel_pair
#print axioms Manuscript.Details.backward_pair

