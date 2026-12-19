import checks.AllLimitLaws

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
variable {Z : Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {F : Ω → Lone T} {G : Ω → Lone s}
variable {Δ : Type*} [m' : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ≥0 m'} {M : HalfLine.Rain a Q 𝓖} {Y : HalfLine.Process Δ}
  {v : HalfLine.SpaceDensity Δ} {ρs : ℕ → ProbabilityMeasure SampleSpace}

theorem compact_convergence (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hv : HalfLine.WeakEquation M μ Y v) (T : ℝ) :
    TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
      (sampleField R μ T) (𝓝[>] 0) (Statement.densityL1 v T) (fun _ => P) Q := by
  refine ⟨fun d => (sampleField_meas R μ T d).aemeasurable,
    (Statement.densityL1_measurable hv.1.predictable T).aemeasurable,?_⟩
  by_contra h
  obtain ⟨D,hD,hd⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨δ,ht,hδ⟩ := exists_seq_forall_of_frequently
    (hd.and_eventually (eventually_mem_set.mpr self_mem_nhdsWithin))
  obtain ⟨κ,ρ,_,hl⟩ := extract_limit R ha μ (fun i => (hδ i).2) ht
  have he : ρ.map (finiteView T) = (Q.map (Statement.densityL1 v T)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (all_limit_laws hl ha hv T)
  have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl.converge
    (finiteView_cont T)
  rw [he] at ht'
  obtain ⟨i,hi⟩ := (ht'.eventually hD).exists
  have hm : (samplingLaw R μ (δ (κ i))).map (finiteView T) =
      (P.map (sampleField R μ T (δ (κ i)))).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (sample_field_marginal R ha μ T (hδ (κ i)).2)
  exact (hδ (κ i)).1 (hm ▸ (show (samplingLaw R μ (δ (κ i))).map (finiteView T) ∈ D from hi))

theorem compact_cutoff {𝓕 : Filtration ℝ≥0 m} (N : HalfLine.Rain a P 𝓕)
    (ha : a ∈ Ioo (1:ℝ) 2) (hv : HalfLine.WeakEquation M μ Y v) (T : ℝ) :
    TendstoInDistribution (Ω := fun _ : ℝ => Ω) (m := fun _ => m)
      (fun d => Statement.densityL1 (Statement.cutoffDensity N μ d) T)
      (𝓝[>] 0) (Statement.densityL1 v T) (fun _ => P) Q := by
  simp_rw [Statement.cutoffL1]
  exact compact_convergence N.extend ha hv T

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.compact_convergence
#print axioms Manuscript.Mesh.compact_cutoff

