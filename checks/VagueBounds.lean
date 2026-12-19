import checks.OpenExhaustion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open TopologicalSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {U V K : Set X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {f : X → ℝ}
  {E : Type*} [MeasurableSpace E] {Y : E → Measure X}

def FiniteInside (U : Set X) (μ : Measure X) :=
  ∀ K : Set X, IsCompact K → K ⊆ U → μ K < ∞

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma vague_bounds (hfin : FiniteInside U μ) (hK : IsCompact K) (hV : IsOpen V) (hs : V ⊆ U)
    (hf : Continuous f) (hc : HasCompactSupport f) (ht : tsupport f ⊆ V)
    (he : EqOn f 1 K) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    μ K ≤ ENNReal.ofReal (∫ x, f x ∂μ) ∧ ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ V := by
  classical
  have hg : Integrable ((tsupport f).indicator (fun _ => (1:ℝ))) μ :=
    (integrable_indicator_iff (isClosed_tsupport f).measurableSet).mpr
      (integrableOn_const (hfin _ hc (ht.trans hs)).ne)
  have hp (x) : 0 ≤ f x := (hb x).1
  have hi : Integrable f μ := by
    refine hg.mono hf.measurable.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_eq_abs,abs_of_nonneg (hp x),norm_eq_abs,indicator_apply]
    split
    · simpa using (hb x).2
    next hx =>
      rw [show f x = 0 from not_ne_iff.mp (fun h => hx (subset_tsupport f h))]
      simp
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  constructor
  · rw [← lintegral_indicator_one (μ := μ) hK.measurableSet]
    apply lintegral_mono
    intro x
    rw [indicator_apply]
    split
    next hx => simp [he hx]
    exact bot_le
  · rw [← lintegral_indicator_one (μ := μ) hV.measurableSet]
    apply lintegral_mono
    intro x
    rw [indicator_apply]
    split
    · exact ENNReal.ofReal_le_one.mpr (hb x).2
    next hx =>
      change ENNReal.ofReal (f x) ≤ 0
      rw [show f x = 0 from not_ne_iff.mp (fun h => hx (ht (subset_tsupport f h)))]
      simp

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.vague_bounds

