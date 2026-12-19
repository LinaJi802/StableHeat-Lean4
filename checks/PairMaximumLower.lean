import checks.AbsoluteInteraction

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma pair_max_algebra (x y : ℝ) :
    x^2 + x * (y-x) + |x * (y-x)| ≤ max (x^2) (y^2) := by
  rcases le_total (x*(y-x)) 0 with h|h
  · rw [abs_of_nonpos h]
    linarith only [le_max_left (x^2) (y^2)]
  rw [abs_of_nonneg h]
  linarith only [le_max_right (x^2) (y^2),sq_nonneg (y-x)]

omit [IsProbabilityMeasure P] in
theorem pair_max_lower (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (ho : (∫ w, X w * (Y w - X w) ∂P) = 0) :
    (∫ w, X w^2 ∂P) + (∫ w, |X w * (Y w - X w)| ∂P) ≤
      ∫ w, max (X w^2) (Y w^2) ∂P := by
  have hi : Integrable (fun w => X w * (Y w - X w)) P := hx.integrable_mul (hy.sub hx)
  have hm : Integrable (fun w => max (X w^2) (Y w^2)) P := hx.integrable_sq.sup hy.integrable_sq
  have hu := integral_mono ((hx.integrable_sq.add hi).add hi.abs) hm
    (fun w => pair_max_algebra (X w) (Y w))
  rwa [integral_add' (hx.integrable_sq.add hi) hi.abs,integral_add' hx.integrable_sq hi,ho,
    add_zero] at hu

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.pair_max_algebra
#print axioms Manuscript.Mesh.pair_max_lower

