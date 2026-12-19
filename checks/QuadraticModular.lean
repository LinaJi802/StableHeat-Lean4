import checks.DenseSquares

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

lemma toll_sq (x : ℝ) : toll x ≤ x^2 :=
  (toll_smallLarge x).trans (min_le_left _ _)

lemma cost_of_square (hm : Known ℱ F)
    (hi : MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a))) : FiniteCost P a ℱ F := by
  refine ⟨hm,hi.integrable_sq.mono' (toll_cont.measurable.comp hm.meas).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)⟩
  rw [Real.norm_of_nonneg (toll_nn _)]
  exact toll_sq _

lemma gap_of_square (hx : MemLp X 2 P) (hy : MemLp Y 2 P) :
    Poisson.gap P X Y ≤ ENNReal.ofReal (dist (hx.toLp _) (hy.toLp _) ^ 2) := by
  have hi : Integrable (fun w => (X w-Y w)^2) P := (hx.sub hy).integrable_sq
  rw [distance_square,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (toll_sq _)

lemma dime_exact (n) : ENNReal.ofReal (step n) = dime n := by
  rw [step,dime,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

lemma fast_charge [IsProbabilityMeasure P] (hm : Known ℱ F)
    (hi : MemLp (uncurry F) 2 (P.prod (StableHeat.intensity a)))
    {D₀ : ℕ → Poisson.Field Ω} (hd : ∀ n, Plan a ℱ t s (D₀ n))
    (he : ∀ n, dist (hi.toLp _) ((plan_memLp (hd n) P).toLp _) ^ 2 < step n) :
    ∀ᵐ w ∂P, Tendsto (fun n => Joint.charge a (D₀ n) F w) atTop (𝓝 0) := by
  refine (pathwise_charge (D := D₀) hm.meas (cost_of_square hm hi).finite
    (fun n => (hd n).measurable) ?_).1
  exact fun n => (gap_of_square hi (plan_memLp (hd n) P)).trans
    ((ENNReal.ofReal_le_ofReal (he n).le).trans_eq (dime_exact n))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.toll_sq
#print axioms Manuscript.Mesh.cost_of_square
#print axioms Manuscript.Mesh.gap_of_square
#print axioms Manuscript.Mesh.dime_exact
#print axioms Manuscript.Mesh.fast_charge

