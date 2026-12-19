import checks.ConvolutionPower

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
variable {x y h c C : ℝ} {B D : ℝ → ℝ → ℝ} {W U : ℝ × ℝ → ℝ}
  {e z q : ℝ × ℝ} {L : Set (ℝ × ℝ)}

def shiftInput (P : Measure Ω) (a T : ℝ) (u : SPDE.Density Ω)
    (W : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  inputPower P a T (weightedRoot a u (fromKernel W z))

lemma shiftInput_meas (P : Measure Ω) [IsProbabilityMeasure P] (T) (ha : 0 < a)
    (hu : SPDE.Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x) (hm : Measurable W) :
    Measurable (shiftInput P a T u W) := by
  simp_rw [funext (fun z => (show shiftInput P a T u W z = _ from
    (markEnergy_input P T ha hu hn hm z).symm))]
  exact (markEnergy_meas a hu hm).lintegral_prod_right'

omit m in
lemma markEnergy_int (a) (u : SPDE.Density Ω) (hm : Measurable W) (p : Ω × ℝ × ℝ) :
    (∫⁻ z, markEnergy a u W z p) =
      kernelPower a W * ENNReal.ofReal (Joint.panel u p.1 p.2) := by
  have hh : Measurable (fun z => ENNReal.ofReal (|W z| ^ a)) :=
    ((continuous_abs.measurable.comp hm).pow_const a).ennreal_ofReal
  unfold markEnergy
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact congrArg (· * _) ((measurePreserving_sub_right volume p.2).lintegral_comp hh)

theorem shiftInput_total (P : Measure Ω) [IsProbabilityMeasure P] (T) (ha : 0 < a)
    (hu : SPDE.Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x) (hm : Measurable W) :
    (∫⁻ z, shiftInput P a T u W z) = kernelPower a W * flowPower P T u := by
  unfold shiftInput
  simp_rw [← markEnergy_input P T ha hu hn hm]
  rw [lintegral_lintegral_swap (markEnergy_meas a hu hm).aemeasurable]
  simp_rw [markEnergy_int a u hm]
  have hm' : Measurable (fun p : Ω × ℝ × ℝ => ENNReal.ofReal (Joint.panel u p.1 p.2)) := (Joint.mpanel hu).ennreal_ofReal
  rw [lintegral_const_mul _ hm',field_occupation P T hu]

end Details

end Manuscript

#print axioms Manuscript.Details.shiftInput_meas
#print axioms Manuscript.Details.markEnergy_int
#print axioms Manuscript.Details.shiftInput_total

