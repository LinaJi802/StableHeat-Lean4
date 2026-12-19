import checks.MeasurableRealization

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

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}


theorem CoupledLaw.area_gap (h : CoupledLaw R μ δ η ρ)
    (hg : ∀ n, ξ < (Cloud.base a).real (Area.apart a μ (δ n) (η n) ξ)) :
    ∃ (X Y : SPDE.Path (Source ρ)) (u v : SPDE.Density (Source ρ)),
      SPDE.Solution h.common μ X u ∧ SPDE.Solution h.common μ Y v ∧
      Measurable (fun z : Source ρ × ℝ => X z.2 z.1) ∧
      Measurable (fun z : Source ρ × ℝ => Y z.2 z.1) ∧
      ξ ≤ (prob ρ).real {w | ξ ≤ |Area.area X w - Area.area Y w|} := by
  obtain ⟨X₀,Y₀,u,v,hu,hv,hx,hy⟩ := h.solutions
  obtain ⟨X,hX,hX'⟩ := joint_version ((Paper.weakSolution_iff h.range_a).mpr hx)
  obtain ⟨Y,hY,hY'⟩ := joint_version ((Paper.weakSolution_iff h.range_a).mpr hy)
  refine ⟨X,Y,u,v,hX.solution h.range_a,hY.solution h.range_a,hX',hY',?_⟩
  have hx' := area_from_field hX.predictable hX.nonneg hX.represents (hu 3)
  have hy' := area_from_field hY.predictable hY.nonneg hY.represents (hv 3)
  have he := h.closed_gap hg
  have hp : MeasurePreserving (raw ρ) (prob ρ) (ρ : Measure Space) := completion_preserves _
  rw [← hp.measureReal_preimage (separated_closed ξ).measurableSet.nullMeasurableSet] at he
  refine he.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hx',hy'] with w hw hw' hm
  exact (show ξ ≤ shift (raw ρ w) from hm).trans_eq
    (congrArg₂ (fun b c : ℝ => |b-c|) hw hw')

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.CoupledLaw.area_gap

