import checks.SeparationByCompactness
import checks.SpatialSolution
import checks.SpatialBox

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

theorem signed_gap_in_box (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : 0 < (μ : Measure ℝ) (Icc (-(1:ℝ)/4) (1/4))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : Noise a P ℱ)
      (X Y : SPDE.Path Ω) (u v : SPDE.Density Ω),
      SPDE.Solution N μ X u ∧ SPDE.Solution N μ Y v ∧
      Measurable (fun z : Ω × ℝ => X z.2 z.1) ∧ Measurable (fun z : Ω × ℝ => Y z.2 z.1) ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |∫ s in Icc (1:ℝ) 3,
        (SPDE.eval (X s w) (fun _ => 1) - SPDE.eval (Y s w) (fun _ => 1))|} := by
  exact signed_gap ha hl (Spatial.positive_ne hμ)

/-- First center the initial measure, construct the joint pair, then undo
one and the same spatial shift of the solutions and of their common rain. -/
theorem signed_gap_translated (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : Noise a P ℱ)
      (X Y : SPDE.Path Ω) (u v : SPDE.Density Ω),
      SPDE.Solution N μ X u ∧ SPDE.Solution N μ Y v ∧
      Measurable (fun z : Ω × ℝ => X z.2 z.1) ∧ Measurable (fun z : Ω × ℝ => Y z.2 z.1) ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |∫ s in Icc (1:ℝ) 3,
        (SPDE.eval (X s w) (fun _ => 1) - SPDE.eval (Y s w) (fun _ => 1))|} := by
  obtain ⟨x,hx⟩ := Spatial.positive_box hμ
  obtain ⟨Ω,m,P,hP,ℱ,N,X,Y,u,v,h₁,h₂,hm,hn,ξ,hξ,hg⟩ := signed_gap_in_box ha hl hx
  have hu := Spatial.move_solution (-(x:ℝ)) h₁
  have hv := Spatial.move_solution (-(x:ℝ)) h₂
  rw [Spatial.recenter_back] at hu hv
  refine ⟨Ω,m,P,hP,ℱ,Spatial.moveNoise (-(x:ℝ)) N,_,_,_,_,hu,hv,Spatial.pair_spatial _ hm,
    Spatial.pair_spatial _ hn,ξ,hξ,?_⟩
  simpa only [Spatial.integral_gap] using hg

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.signed_gap_in_box
#print axioms Manuscript.Mesh.Coupled.signed_gap_translated

