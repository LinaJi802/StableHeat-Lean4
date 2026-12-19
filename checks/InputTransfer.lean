import checks.TonelliConvolution
import checks.HolderGeneral
import checks.TranslationContinuity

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

lemma input_restricted (a T) [IsProbabilityMeasure P] (ha : 0 < a)
    (hu : SPDE.Predictable ℱ u) (hn : ∀ t w x, 0 ≤ u t w x)
    (hm : Measurable W) (hw : MemLp W (ENNReal.ofReal a) volume)
    (hi : flowPower P T u < ∞) (L : Set (ℝ × ℝ)) :
    (∀ᵐ z ∂volume.restrict L, shiftInput P a T u W z < ∞) ∧
    Budget (volume.restrict L) (fun z => (shiftInput P a T u W z).toReal)
      ((kernelPower a W).toReal * (flowPower P T u).toReal) := by
  have ht := shiftInput_total P T ha hu hn hm
  have hb : (∫⁻ z in L, shiftInput P a T u W z) ≤ kernelPower a W * flowPower P T u :=
    (setLIntegral_le_lintegral L _).trans_eq ht
  have hf := ENNReal.mul_lt_top (kernelPower_finite ha hm hw) hi
  have hx := shiftInput_meas P T ha hu hn hm
  refine ⟨ae_lt_top hx (hb.trans_lt hf).ne, Budget.of_cap hx.ennreal_toReal
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) (by positivity) ?_⟩
  rw [← ENNReal.toReal_mul,ENNReal.ofReal_toReal hf.ne]
  exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le).trans hb

end Details

end Manuscript

#print axioms Manuscript.Details.input_restricted

