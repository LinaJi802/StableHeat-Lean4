import StableHeat.Geometric.Gap

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Geometric
variable {x y u v ε : ℝ}

def psi (x y : ℝ) := √(x*y)

lemma psi_eq (hx : 0 ≤ x) (y : ℝ) : psi x y = √x * √y :=
  Real.sqrt_mul hx y

lemma psi_grad (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun z => psi z y) (Geometric.slope x y) x ∧
    HasDerivAt (fun z => psi x z) (Geometric.slope y x) y := by
  constructor
  · have hh := (Real.hasDerivAt_sqrt hx.ne').mul_const (√y)
    rw [show 1 / (2 * √x) * √y = Geometric.slope x y by unfold Geometric.slope; ring] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz
    exact psi_eq hz.le y
  · have hh := (Real.hasDerivAt_sqrt hy.ne').const_mul (√x)
    rw [show √x * (1 / (2 * √y)) = Geometric.slope y x by unfold Geometric.slope; ring] at hh
    exact hh.congr_of_eventuallyEq (.of_forall fun z => psi_eq hx.le z)

lemma ratio_loss (hx : 0 < x) (hy : 0 < y) (u v : ℝ) :
    gap x y u v = 1/2 * psi x y * (√(u/x)-√(v/y))^2 := by
  have h := gap_ratio (u:=u/x) (v:=v/y) hx hy
  rw [mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne'] at h
  rw [psi_eq hx.le]
  linarith

theorem exact_loss (hx : 0 < x) (hy : 0 < y) (hu : 0 ≤ x+u) (hv : 0 ≤ y+v) :
    psi (x+u) (y+v) - psi x y - (Geometric.slope x y*u + Geometric.slope y x*v) =
    -(1/2) * psi x y * (√(1+u/x)-√(1+v/y))^2 := by
  have h := ratio_loss hx hy (x+u) (y+v)
  rw [gap_eq hx hy hu hv,add_div,add_div,div_self hx.ne',div_self hy.ne'] at h
  rw [psi_eq hu,psi_eq hx.le] at *
  linarith only [h,slope_sum hx hy]

end Details

end Manuscript

#print axioms Manuscript.Details.psi_grad
#print axioms Manuscript.Details.ratio_loss
#print axioms Manuscript.Details.exact_loss

