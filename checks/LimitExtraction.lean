import checks.ProkhorovFields

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {p : StableHeat.Mark} {i j n : ℕ} {K : Set StableHeat.Mark} {ν : Measure StableHeat.Mark}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d : ℝ} {R : Rain a P ℱ} {δ : ℕ → ℝ} {μ : SPDE.State}
  [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure SampleSpace} {κ : ℕ → ℕ}

lemma sampling_before (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ d) :
    (samplingLaw R μ d : Measure SampleSpace).map (record limitProjection limitMarks) =
      P.map (record (fun i => sampleField R μ i d) R.N) := by
  rw [sampling_measure,Measure.map_map (record_meas
    (fun i => (projection_cont i).measurable) marks_vague.measurable) (sampling_meas _ _ _)]
  exact Measure.map_congr ((rain_enclosed R ha).mono fun w hw => Prod.ext rfl hw)

theorem extract_limit (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝[>] 0)) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure SampleSpace), StrictMono κ ∧
      LimitSamples R μ (δ ∘ κ) (samplingLaw R μ ∘ (δ ∘ κ)) ρ limitProjection limitMarks := by
  obtain ⟨κ,ρ,hk,h⟩ := sampling_subsequence R ha μ hd
  exact ⟨κ,ρ,hk,fun _ => hd _,ht.comp hk.tendsto_atTop,
    projection_cont,marks_vague,h,fun i => sampling_before R ha μ (δ (κ i))⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.sampling_before
#print axioms Manuscript.Mesh.extract_limit

