import checks.TimeSlab

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}

lemma translate_continuous_one (h : MemLp f (1) volume) :
    Continuous (fun e => kernelNorm 1 (translatedDifference f e)) := by

  let G : ℝ × ℝ → C(ℝ × ℝ, ℝ × ℝ) := fun e => ⟨fun z => z + e,by fun_prop⟩
  have hc : Continuous G := ContinuousMap.continuous_of_continuous_uncurry G
    (show Continuous (fun p : (ℝ × ℝ) × ℝ × ℝ => p.2 + p.1) by fun_prop)
  have hp (e) : MeasurePreserving (G e) volume volume := measurePreserving_add_right _ e
  have hh : Continuous (fun _ : ℝ × ℝ => h.toLp f) := continuous_const
  have hl := ((hh.compMeasurePreservingLp hc hp ENNReal.one_ne_top).sub hh).norm
  refine hl.congr fun e => ?_
  unfold kernelNorm
  rw [ENNReal.ofReal_one]
  exact Lp.norm_toLp (translatedDifference f e) ((h.comp_measurePreserving (hp e)).sub h)

theorem translation_limit_one (h : MemLp f (1) volume) :
    Tendsto (fun e => kernelNorm 1 (translatedDifference f e)) (𝓝 0) (𝓝 0) := by
  have hz : translatedDifference f 0 = 0 := by ext; simp [translatedDifference]
  have hl := (translate_continuous_one h).tendsto 0
  simpa only [hz,kernelNorm,ENNReal.ofReal_one,eLpNorm_zero,ENNReal.toReal_zero] using hl

lemma kernel_one (hf : Integrable f) :
    kernelNorm 1 f = ∫ z, |f z| := by
  rw [kernelNorm,ENNReal.ofReal_one,← Lp.norm_toLp _ (memLp_one_iff_integrable.mpr hf)]
  exact (L1.norm_eq_integral_norm _).trans <| integral_congr_ae <|
    (memLp_one_iff_integrable.mpr hf).coeFn_toLp.mono fun x hx => by
      dsimp only
      rw [hx,Real.norm_eq_abs]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.translate_continuous_one
#print axioms Manuscript.Mesh.translation_limit_one
#print axioms Manuscript.Mesh.kernel_one

