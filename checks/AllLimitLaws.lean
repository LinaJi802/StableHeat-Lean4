import checks.SmoothingLaw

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

lemma on_half (h : SPDE.Solution Z μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (T) :
    Represents P u (Statement.densityL1 (fun t : ℝ≥0 => u t) T) := by
  filter_upwards [Statement.representsL1 (weak_half h ha).1 T] with w hw
  exact (Statement.densityOn_restrict u T w).symm.trans hw.2.symm

theorem all_limit_laws (h : LimitSamples R μ δ ρs ρ limitProjection limitMarks)
    (ha : a ∈ Ioo (1:ℝ) 2) (hv : HalfLine.WeakEquation M μ Y v) (T : ℝ) :
    (ρ : Measure SampleSpace).map (finiteView T) = Q.map (Statement.densityL1 v T) := by
  obtain ⟨𝓖,Z,X,u,_,hr,_,hu⟩ := h.solution_by_tests ha
  have he := ((hr ⌈T⌉₊).truncate (Nat.le_ceil T)).unique (on_half hu ha T)
  have hh : finiteView T ∘ forget (ρ : Measure SampleSpace) =ᵐ[(ρ : Measure SampleSpace).completion]
      Statement.densityL1 (fun t : ℝ≥0 => u t) T := he
  rw [← density_by_smoothing (weak_half hu ha) hv ha,← Measure.map_congr hh,
    ← Measure.map_map (finiteView_cont T).measurable (mforget _),(completion_preserves _).map_eq]

lemma sample_field_marginal (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ T)
    (hd : 0 < d) :
    (samplingLaw R μ d : Measure SampleSpace).map (finiteView T) =
      P.map (sampleField R μ T d) := by
  rw [sampling_measure,Measure.map_map (finiteView_cont T).measurable (sampling_meas _ _ _),
    Measure.map_congr (finiteView_eq R ha μ T hd)]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.on_half
#print axioms Manuscript.Mesh.all_limit_laws
#print axioms Manuscript.Mesh.sample_field_marginal

