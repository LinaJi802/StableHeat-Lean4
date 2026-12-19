import checks.WindowLp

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

def kernelNorm (a : ℝ) (W : ℝ × ℝ → ℝ) := (eLpNorm W (ENNReal.ofReal a) volume).toReal

lemma kernelNorm_eq (ha : 0 < a) (hm : Measurable W) :
    kernelNorm a W = (kernelPower a W).toReal ^ (1/a) := by
  rw [kernelNorm,kernelPower_norm ha hm,ENNReal.toReal_rpow]

lemma translate_continuous (ha : 1 < a) (h : MemLp W (ENNReal.ofReal a) volume) :
    Continuous (fun e => kernelNorm a (translatedDifference W e)) := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨by simpa using ENNReal.ofReal_le_ofReal ha.le⟩
  let G : ℝ × ℝ → C(ℝ × ℝ, ℝ × ℝ) := fun e => ⟨fun z => z + e,by fun_prop⟩
  have hc : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G
    (show Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2 + p.1) by fun_prop)
  have hp (e) : MeasurePreserving (G e) volume volume := measurePreserving_add_right _ e
  have hh : Continuous (fun _ : ℝ × ℝ => h.toLp W) := continuous_const
  have hl := ((hh.compMeasurePreservingLp hc hp ENNReal.ofReal_ne_top).sub hh).norm
  refine hl.congr fun e => ?_
  exact Lp.norm_toLp (translatedDifference W e) (translatedDifference_lp h e)

theorem translation_limit (ha : 1 < a) (h : MemLp W (ENNReal.ofReal a) volume) :
    Tendsto (fun e => kernelNorm a (translatedDifference W e)) (𝓝 0) (𝓝 0) := by
  have hz : translatedDifference W 0 = 0 := by ext; simp [translatedDifference]
  have hl := (translate_continuous ha h).tendsto 0
  simpa only [hz,kernelNorm,eLpNorm_zero,ENNReal.toReal_zero] using hl

theorem window_translation_limit (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T) :
    Tendsto (fun e => kernelNorm a (translatedDifference (windowK T) e)) (𝓝 0) (𝓝 0) :=
  translation_limit ha.1 (windowK_lp ha hT)

end Details

end Manuscript

#print axioms Manuscript.Details.kernelNorm_eq
#print axioms Manuscript.Details.translate_continuous
#print axioms Manuscript.Details.translation_limit
#print axioms Manuscript.Details.window_translation_limit

