import checks.ThickMoment

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)

omit m in
lemma thin_piece (hh : 0 < h) (hB : 0 < B) {ω : Ω} (ξ x y : ℝ)
    (hu : Represents (X s ω) (u s ω)) (hv : Represents (Y s ω) (v s ω)) :
    thinKernel u v h ξ B (x,s,ω) y ≤ √6 / B * thickKernel u v h ξ (x,s,ω) y := by
  have hm := band_nonneg ξ (totalAt u v (x,s,ω) y)
  have h₂ := heat_pos (show 0 < 2*h by positivity) x y
  have h₃ := amount_nn X Y s (show 0 < 3*h by positivity) y ω
  rw [thinKernel,thickKernel,A_eval hu hv h x]
  change (if B ≤ amount X Y s h x ω then heatTest h x y*bandInd ξ (totalAt u v (x,s,ω) y)
    else 0) ≤ √6/B * (heatTest (2*h) x y *
      (bandInd ξ (totalAt u v (x,s,ω) y)*Aₛ u v (3*h) (y,s,ω)))
  rw [A_eval hu hv (3*h) y]
  split
  next h₁ =>
    have hl := (mul_le_mul_of_nonneg_left h₁ (heat_pos hh x y).le).trans
      (amount_pair X Y s hh x y ω)
    rw [div_mul_eq_mul_div,le_div_iff₀ hB]
    linarith only [mul_le_mul_of_nonneg_right hl hm]
  positivity

omit m in
theorem thin_le_thick (hh : 0 < h) (hB : 0 < B) {ω : Ω}
    (hu : Represents (X s ω) (u s ω)) (hv : Represents (Y s ω) (v s ω))
    (hi : Integrable (thickKernel u v h ξ (x,s,ω))) :
    thin u v h ξ B (x,s,ω) ≤ √6/B * thick u v h ξ (x,s,ω) := by
  rw [thin,thick,← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => (thin_bounds _ _ hh _ _ _ _).1)
    (hi.const_mul _) (ae_of_all _ fun y => thin_piece hh hB ξ x y hu hv)

end Details

end Manuscript

#print axioms Manuscript.Details.thin_piece
#print axioms Manuscript.Details.thin_le_thick

