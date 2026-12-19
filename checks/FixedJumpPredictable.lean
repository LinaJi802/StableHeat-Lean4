import checks.StaticInput
import checks.GenuineCompensator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}
open Growth.Sampling Growth.Sampling.Quadratic
variable (q : Jump.Tune)

def fixedJump (a T h x ε : ℝ) (X Y : SPDE.Path Ω)
    (u v : SPDE.Density Ω) (p : Ω × Mark) :=
  let D := priorHeat (fun _ => h) x X p - priorHeat (fun _ => h) x Y p
  let A := priorHeat (fun _ => h) x X p + priorHeat (fun _ => h) x Y p
  let l := markHeat a (fun _ => h) x u p
  let r := markHeat a (fun _ => h) x v p
  Physical.omega T (p.2.1+h) x *
    (q.φ (D+(l-r)) (A+ε+(l+r)) - q.φ D (A+ε))

lemma known_of_mark {F : Ω × Mark → ℝ} (hf : MarkReal ℱ F) :
    Known ℱ (curry F) := by
  let _ := pred ℱ
  let _ := predict ℱ
  unfold MarkReal at hf
  have he := hf.comp ((predict_time ℱ).prodMk (predict_mark ℱ).snd)
  exact he

omit [IsProbabilityMeasure P] in
lemma fixed_known (hx : SPDE.Solution N μ X u) (hy : SPDE.Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (T h x ε) :
    Known ℱ (curry (fixedJump q a T h x ε X Y u v)) := by
  have hs := heat_surface_meas (measurable_const (a := h)) x
  have hf := (earlier_eval (hx.segment 0) ha hs).mark
  have hg := (earlier_eval (hy.segment 0) ha hs).mark
  have hu := shock_mark hs hx.predictable a
  have hv := shock_mark hs hy.predictable a
  let _ := pred ℱ
  have hw : MarkReal ℱ (fun p => Physical.omega T (p.2.1+h) x) :=
    param_P (measurable_const.sub (((Growth.past_time ℱ).comp measurable_fst).add_const h))
      measurable_const (Geometric.mconst ψ_meas)
  exact known_of_mark (hw.mul ((q.mφ ((hf.sub hg).add (hu.sub hv))
    (((hf.add hg).add_const ε).add (hu.add hv))).sub
      (q.mφ (hf.sub hg) ((hf.add hg).add_const ε))))

end Details

end Manuscript

#print axioms Manuscript.Details.known_of_mark
#print axioms Manuscript.Details.fixed_known

