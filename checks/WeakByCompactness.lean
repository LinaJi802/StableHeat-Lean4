import checks.ProjectionAllTimes
import checks.ObservationByTests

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

lemma weak_half (h : SPDE.Solution Z μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    HalfLine.WeakEquation (HalfLine.down (Counting.toRain Z)) μ
      (fun t => X t) (fun t => u t) :=
  (HalfLine.weakEquation_iff ha).mpr (HalfLine.restrict_solution
    (R := Counting.toRain Z) ((Paper.weakSolution_iff ha).mpr h))

theorem weak_by_compactness (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (N : HalfLine.Rain a P 𝓖)
      (Y : HalfLine.Process Ω) (v : HalfLine.SpaceDensity Ω), HalfLine.WeakEquation N μ Y v := by
  have hd : Tendsto step atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_limit,Eventually.of_forall step_pos⟩
  obtain ⟨κ,L,_,h⟩ := extract_limit (Counting.toRain (Cloud.noise a)) ha μ step_pos hd
  obtain ⟨𝓖,Z,X,u,_,_,_,hu⟩ := h.solution_by_tests ha
  exact ⟨_,_,_,inferInstance,_,_,_,_,weak_half hu ha⟩

theorem existence_by_compactness : Manuscript.Existence := by
  intro a ha μ
  obtain ⟨Ω,m,P,hP,𝓕,R,X,v,h⟩ := weak_by_compactness ha μ
  exact ⟨Ω,m,P,hP,𝓕,R.N,X,v,Manuscript.noise R,(Manuscript.solution_iff R ha).mpr h⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.weak_half
#print axioms Manuscript.Mesh.weak_by_compactness
#print axioms Manuscript.Mesh.existence_by_compactness

