import checks.StrictPairGap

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

lemma window_one_square (x y : ℝ) :
    x^2 ≤ (10001/10000) * y^2 + 10001 * (x-y)^2 := by
  linarith only [sq_nonneg (10000 * (x-y) - y)]

lemma window_two_squares (x y u v : ℝ) :
    max (x^2) (y^2) ≤ (10001/10000) * max (u^2) (v^2) +
      10001 * ((x-u)^2 + (y-v)^2) := by
  apply max_le
  · linarith only [window_one_square x u,le_max_left (u^2) (v^2),sq_nonneg (y-v)]
  linarith only [window_one_square y v,le_max_right (u^2) (v^2),sq_nonneg (x-u)]

lemma pair_transfer_algebra (hx : 0 < x)
    (hy : (2003/2000)*x ≤ y)
    (hz : y ≤ (10001/10000) * z + 10001 * ε)
    (he : ε ≤ x / 100000000) :
    (1001/1000)*x < z := by
  linarith only [hx,hy,hz,he]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.window_one_square
#print axioms Manuscript.Mesh.window_two_squares
#print axioms Manuscript.Mesh.pair_transfer_algebra

