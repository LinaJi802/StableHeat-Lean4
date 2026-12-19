import checks.RegularField

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE SPDE.Dynkin Counting Poisson Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d t s T v : ℝ} {μ ν : SPDE.State} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {R : Rain a P ℱ}

lemma smooth_global_one : SPDE.Smooth (fun _ => 1) := by
  refine ⟨contDiff_const,1,zero_le_one,fun x => ?_⟩
  simp [lap]

omit m in
lemma output_mass (X : SPDE.Path Ω) (t w) :
    output X (fun _ => 1) 0 t w = mass (X t w) - mass (X 0 w) := by
  simp [output,drift,lap,eval_one,show ∀ ν : SPDE.State, SPDE.eval ν (fun _ => 0) = 0 by
    simp [SPDE.eval]]

variable [IsProbabilityMeasure P]
theorem regular_mass_integral (h : CutSolution R d μ X u) (T) :
    IntegralOn R.toNoise (cutJump a d u) T (fun t w => mass (X t w) - mass μ) := by
  refine ⟨h.cadlag.mono fun _ hw => (hw.continuous_comp mass_cont).sub
    (IsCadlag.const (c := mass μ)),?_⟩
  intro t ht
  rw [cutJump_segment]
  apply LocalIntegral.prob _ ht.1
  apply ((h.equation 0 le_rfl t ht.1 _ smooth_global_one).localIntegral
    (mcutInput _ _ _ _ h.predictable measurable_const)).congr
  filter_upwards [h.initial] with w hw
  rw [output_mass,hw]

end Details

end Manuscript

#print axioms Manuscript.Details.smooth_global_one
#print axioms Manuscript.Details.output_mass
#print axioms Manuscript.Details.regular_mass_integral

