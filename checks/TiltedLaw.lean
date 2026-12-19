import checks.MixingStatement
import checks.PointDistribution
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Scales
open StableHeat

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {P : Measure Ω} {Q : Measure Ω'} {X : Ω → E} {Y : Ω' → E}

lemma change_measure (h : IdentDistrib X Y P Q) {w : E → ℝ≥0∞} (hw : Measurable w) :
    IdentDistrib X Y (P.withDensity (w ∘ X)) (Q.withDensity (w ∘ Y)) := by
  have hx := h.aemeasurable_fst
  have hy := h.aemeasurable_snd
  have hx' := hx.mono_ac (withDensity_absolutelyContinuous P (w ∘ X))
  have hy' := hy.mono_ac (withDensity_absolutelyContinuous Q (w ∘ Y))
  refine ⟨hx',hy',Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map' hf.aemeasurable hx',lintegral_map' hf.aemeasurable hy']
  change (∫⁻ x, (f ∘ X) x ∂P.withDensity (w ∘ X)) = ∫⁻ y, (f ∘ Y) y ∂Q.withDensity (w ∘ Y)
  rw [lintegral_withDensity_eq_lintegral_mul₀ (hw.comp_aemeasurable hx) (hf.comp_aemeasurable hx),
    lintegral_withDensity_eq_lintegral_mul₀ (hw.comp_aemeasurable hy) (hf.comp_aemeasurable hy)]
  exact (h.comp (hw.mul hf)).lintegral_eq

lemma probability_transfer (h : IdentDistrib X Y P Q) (hp : IsProbabilityMeasure P) :
    IsProbabilityMeasure Q := by
  have he := h.measure_mem_eq (s := (univ : Set E)) MeasurableSet.univ
  simp only [preimage_univ,hp.measure_univ] at he
  exact ⟨he.symm⟩

lemma covariance_eq (h : IdentDistrib X Y P Q) {f g : E → ℝ} (hf : Measurable f)
    (hg : Measurable g) :
    ProbabilityTheory.covariance (f ∘ X) (g ∘ X) P =
    ProbabilityTheory.covariance (f ∘ Y) (g ∘ Y) Q := by
  unfold ProbabilityTheory.covariance
  rw [(h.comp hf).integral_eq,(h.comp hg).integral_eq]
  exact (h.comp (u := fun z => (f z - ∫ w, (f ∘ Y) w ∂Q) * (g z - ∫ w, (g ∘ Y) w ∂Q))
    ((hf.sub measurable_const).mul (hg.sub measurable_const))).integral_eq

end Scales

end Manuscript

#print axioms Manuscript.Scales.change_measure
#print axioms Manuscript.Scales.probability_transfer
#print axioms Manuscript.Scales.covariance_eq

