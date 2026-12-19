import checks.FoldedIntegral

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

/-- Common extension for the two trials. At the first zero c = 0.
At radius 10 the nonzero tail has coefficient g(10)/99. -/
structure Patch where
  b : ℝ
  hb : 0 < b
  c : ℝ
  g : ℝ → ℝ
  v : ℝ → ℝ
  V : ℝ → ℝ
  eqn : OdeOn (Icc 0 b) V 1 g v
  hV : ContinuousOn V (Icc 0 b)
  g₀ : g 0 = 1
  v₀ : v 0 = 0
  splice : g b = c * poly b

namespace Patch
variable (p : Patch)

def test (x : ℝ) := if |x| ≤ p.b then p.g |x| else p.c*poly x
def slope (x : ℝ) := if |x| ≤ p.b then
  (if x < 0 then -p.v |x| else p.v |x|) else p.c*dpoly x
def well (x : ℝ) := if |x| ≤ p.b then p.V |x| else 0
def drop := p.v p.b-p.c*dpoly p.b

lemma center : p.test 0 = 1 := by simp [test,p.hb.le,p.g₀]

lemma inside (hx : x ∈ Icc 0 p.b) :
    p.test x = p.g x ∧ p.test (-x) = p.g x ∧ p.slope x = p.v x ∧ p.slope (-x) = -p.v x ∧
      p.well x = p.V x ∧ p.well (-x) = p.V x := by
  obtain ⟨h,k⟩ := hx
  rcases h.eq_or_lt with rfl|h
  · simp [test,slope,well,k,p.v₀]
  simp [test,slope,well,abs_of_pos h,k,not_lt.mpr h.le,h]

lemma outside (hx : p.b < x) :
    p.test x = p.c*poly x ∧ p.test (-x) = p.c*poly x ∧
      p.slope x = p.c*dpoly x ∧ p.slope (-x) = -(p.c*dpoly x) ∧
      p.well x = 0 ∧ p.well (-x) = 0 := by
  simp [test,slope,well,abs_of_pos (p.hb.trans hx),not_le.mpr hx,poly,dpoly]

lemma dg (hx : x ∈ Ioo 0 p.b) : HasDerivAt p.g (p.v x) x :=
  (p.eqn.dg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

lemma dv (hx : x ∈ Ioo 0 p.b) : HasDerivAt p.v (x*p.v x+2*(p.V x-1)*p.g x) x :=
  (p.eqn.dv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

lemma cv : ContinuousOn p.v (Icc 0 p.b) := fun x hx => (p.eqn.dv x hx).continuousWithinAt

lemma outer_equation (x : ℝ) :
    HasDerivAt (fun t => p.c*poly t) (p.c*dpoly x) x ∧
    HasDerivAt (fun t => p.c*dpoly t) (x*(p.c*dpoly x) - 2*(p.c*poly x)) x := by
  constructor
  · refine ((((hasDerivAt_id' x).pow 2).sub_const 1).const_mul _).congr_deriv ?_
    simp [dpoly]
  · refine (((hasDerivAt_id' x).const_mul 2).const_mul _).congr_deriv ?_
    unfold poly dpoly
    ring

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.center
#print axioms Manuscript.Enclosure.Patch.inside
#print axioms Manuscript.Enclosure.Patch.outside
#print axioms Manuscript.Enclosure.Patch.dg
#print axioms Manuscript.Enclosure.Patch.dv
#print axioms Manuscript.Enclosure.Patch.cv
#print axioms Manuscript.Enclosure.Patch.outer_equation
