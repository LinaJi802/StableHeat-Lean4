import checks.HeatEnvelope
import checks.LoneTranslation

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

omit m in
lemma decomposition (T) (u : SPDE.Density Ω) (μ : SPDE.State) (w : Ω) (hz : z.1 ≤ T) :
    padded T u w z = heatBox T μ z + noisyPart μ u w z := by
  by_cases h : 0 < z.1
  · have hb : z ∈ band T := band_mem.mpr ⟨h,hz⟩
    simp [padded,heatBox,noisyPart,h,hb,Joint.panel]
  have hb : z ∉ band T := fun e => h (band_mem.mp e).1
  simp [padded,heatBox,noisyPart,h,hb]

omit m in
lemma decomposition_delta (T) (u : SPDE.Density Ω) (μ : SPDE.State) (w : Ω)
    (hz : z.1 ≤ T) (he : (z+e).1 ≤ T) :
    |translatedDifference (padded T u w) e z| ≤
      noiseError μ u e (z,w) + |translatedDifference (heatBox T μ) e z| := by
  unfold translatedDifference
  rw [decomposition T u μ w hz,decomposition T u μ w he]
  unfold noiseError translatedDifference
  dsimp only
  rw [show heatBox T μ (z+e) + noisyPart μ u w (z+e) -
    (heatBox T μ z + noisyPart μ u w z) =
    (noisyPart μ u w (z+e)-noisyPart μ u w z) +
      (heatBox T μ (z+e) - heatBox T μ z) by abel]
  exact abs_add_le _ _

lemma exterior (T : ℝ) (μ : SPDE.State) (hz : z ∉ overlapSet L T e) :
    heatBox T μ (z+e) + heatBox T μ z ≤
      |translatedDifference (heatBox T μ) e z| + 2 * Lᶜ.indicator (heatBox T μ) z := by
  unfold translatedDifference
  by_cases hl : z ∈ L
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hl),mul_zero,add_zero]
    by_cases ht : z ∈ band T
    · have he : z + e ∉ band T := fun h => hz ⟨hl,Ioc_subset_Icc_self (band_mem.mp ht),
        Ioc_subset_Icc_self (band_mem.mp h)⟩
      have h₀ : heatBox T μ (z+e) = 0 := indicator_of_notMem he _
      simpa [h₀] using le_abs_self (heatBox T μ z)
    have h₀ : heatBox T μ z = 0 := indicator_of_notMem ht _
    simpa [h₀] using le_abs_self (heatBox T μ (z+e))
  rw [indicator_of_mem (mem_compl hl)]
  linarith only [le_abs_self (heatBox T μ (z+e) - heatBox T μ z)]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.decomposition
#print axioms Manuscript.Mesh.decomposition_delta
#print axioms Manuscript.Mesh.exterior

