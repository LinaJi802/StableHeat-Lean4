import checks.SecondMarginalProof
import checks.ComparisonProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {a : ℝ} {N : Ω → Measure Mark} {X : Path Ω} {v : Density Ω}
variable (ha : a ∈ Ioo (1:ℝ) 2) (hn : IsNoise a P 𝓕 N) (hx : Solution a P 𝓕 N 0 X v)
include ha hn hx

theorem zero_conditional (t : ℝ≥0) :
    P[(fun w => exp (-SPDE.mass (X t w))) | 𝓕 0] =ᵐ[P] (fun _ => 1) ∧
    P[(fun w => SPDE.mass (X t w)) | 𝓕 0] =ᵐ[P] (fun _ => 0) := by
  let f : ℝ → ℝ := fun _ => 1
  have hf : Datum f := ⟨measurable_const,1,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  obtain ⟨_,U,_,hu,_⟩ := lemma21 a ha
  obtain ⟨h₀,hv,_⟩ := hu f hf
  obtain ⟨h₁,h₂⟩ :=
    (proposition22_by_approximation.{u,u} a ha 0 hn hx).1 0 t bot_le f hf (U f) h₀ hv
  unfold f at h₁ h₂
  simp only [← SPDE.eval_one,SPDE.eval]
  constructor
  · filter_upwards [h₁,initial hn ha hx] with w hw hi
    rw [hw,hi]
    simp
  filter_upwards [h₂,initial hn ha hx] with w hw hi
  rw [hw,hi]
  simp

end Manuscript

#print axioms Manuscript.zero_conditional

