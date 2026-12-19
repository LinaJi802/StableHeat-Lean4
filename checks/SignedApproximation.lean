import checks.SignedSquare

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

lemma square_integrable (hx : MemLp X 2 P) :
    Integrable (fun w => signSquare (X w)) P := by
  refine hx.integrable_sq.mono' (signSquare_cont.comp_aestronglyMeasurable
    hx.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs,signSquare,abs_mul,abs_abs,← pow_two,sq_abs]

lemma dev_bound {ε : ℝ} (hx : Integrable X P) (hy : Integrable Y P)
    (h : dev P X Y < ENNReal.ofReal ε) :
    (∫ w, |X w-Y w| ∂P) < ε := by
  have he : ENNReal.ofReal (∫ w, |X w-Y w| ∂P) = dev P X Y := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply,dev] using
      ofReal_integral_norm_eq_lintegral_eNorm (hx.sub hy)
  exact lt_of_not_ge fun ho => (he.trans_lt h).not_ge (ENNReal.ofReal_le_ofReal ho)

lemma small_square_distance {ε : ℝ} (hx : MemLp X 2 P)
    (hy : Integrable Y P) (hz : MemLp (fun w => signRoot (Y w)) 2 P)
    (h : dev P (fun w => signSquare (X w)) Y < ENNReal.ofReal (ε/2)) :
    dist (hx.toLp X) (hz.toLp _) ^ 2 < ε := by
  have he := dev_bound (square_integrable hx) hy h
  have hi : Integrable (fun w => |signSquare (X w) - Y w|) P :=
    ((square_integrable hx).sub hy).abs
  rw [distance_square]
  refine lt_of_le_of_lt (integral_mono (hx.sub hz).integrable_sq
    (hi.const_mul 2) (fun _ => root_error _ _)) ?_
  rw [integral_const_mul]
  linarith

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.square_integrable
#print axioms Manuscript.Mesh.dev_bound
#print axioms Manuscript.Mesh.small_square_distance

