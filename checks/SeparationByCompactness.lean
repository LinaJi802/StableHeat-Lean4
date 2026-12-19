import checks.SignedAreaProbability
import checks.AreaGapSequences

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

/-- The gap for the integral of the signed mass difference, reconstructed
in the common filtration of the actual weak limit on all integer horizons. -/
theorem signed_gap (ha : a ∈ Ioo (1:ℝ) 2) (hl : Lambda a < 1) (hμ : μ ≠ 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (N : Noise a P ℱ)
      (X Y : SPDE.Path Ω) (u v : SPDE.Density Ω),
      SPDE.Solution N μ X u ∧ SPDE.Solution N μ Y v ∧
      Measurable (fun z : Ω × ℝ => X z.2 z.1) ∧ Measurable (fun z : Ω × ℝ => Y z.2 z.1) ∧
      ∃ ξ > 0, ξ ≤ P.real {w | ξ ≤ |∫ s in Icc (1:ℝ) 3,
        (SPDE.eval (X s w) (fun _ => 1) - SPDE.eval (Y s w) (fun _ => 1))|} := by
  obtain ⟨ξ,hξ,δ,η,hd,he,ht,hu,hg⟩ := Cut.Ranked.gap_from_cauchy ha hl hμ
  obtain ⟨κ,ρ,_,h⟩ := coupled_extract (Counting.toRain (Cloud.noise a)) ha μ hd he ht hu
  obtain ⟨X,Y,u,v,hx,hy,hm,hn,hv⟩ := h.area_gap (fun n => hg (κ n))
  exact ⟨_,_,_,inferInstance,_,_,_,_,_,_,hx,hy,hm,hn,ξ,hξ,
    hv.trans_eq (signed_probability ha hx hy hm hn ξ)⟩

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.signed_gap

