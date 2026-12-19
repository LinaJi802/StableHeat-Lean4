import checks.CommonFiltration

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

abbrev Source (ρ : ProbabilityMeasure Space) := Aug (ρ : Measure Space)
abbrev prob (ρ : ProbabilityMeasure Space) : Measure (Source ρ) := (ρ : Measure Space).completion
abbrev raw (ρ : ProbabilityMeasure Space) : Source ρ → Space := forget (ρ : Measure Space)

lemma left_past (ρ : ProbabilityMeasure Space) (i) :
    PastField (usual ρ) (first i ∘ raw ρ) := by
  intro s hs
  have hm := (measurable_pi_apply i).comp (visible_past hs).fst.fst
  exact (hm.mono (history.le_rightCont s) le_rfl).comp
    (augment_adapted (ρ : Measure Space) history.rightCont s)

lemma right_past (ρ : ProbabilityMeasure Space) (i) :
    PastField (usual ρ) (second i ∘ raw ρ) := by
  intro s hs
  have hm := (measurable_pi_apply i).comp (visible_past hs).fst.snd
  exact (hm.mono (history.le_rightCont s) le_rfl).comp
    (augment_adapted (ρ : Measure Space) history.rightCont s)

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}

theorem CoupledLaw.recover (h : CoupledLaw R μ δ η ρ)
    {γ : ℕ → ℝ} {B : ∀ n : ℕ, Space → Lone n}
    (hh : LimitSamples R μ γ (laws R μ δ η) ρ B marks)
    (hp : ∀ i, PastField (usual ρ) (B i ∘ raw ρ)) :
    ∃ (X : SPDE.Path (Source ρ)) (u : SPDE.Density (Source ρ)),
      (∀ i, Represents (prob ρ) u (B i ∘ raw ρ)) ∧ FullField h.common μ u ∧
      SPDE.Solution h.common μ X u := by
  have hm := fun i => (hh.field_cont i).measurable
  have he : (ρ : Measure Space).map (record B marks) =
      (prob ρ).map (record (fun i => B i ∘ raw ρ) h.common.N) := by
    change _ = (prob ρ).map (record B marks ∘ forget (ρ : Measure Space))
    rw [← Measure.map_map (record_meas hm vague.measurable) (mforget _),
      (completion_preserves (ρ : Measure Space)).map_eq]
  have hs : HorizonLaws R μ γ (fun i => B i ∘ raw ρ) h.common (laws R μ δ η) ρ B marks :=
    ⟨hh.cutoff_pos,hh.cutoff_limit,fun i => (hm i).comp (mforget _),
      hh.field_cont,vague,h.joint_limit,hh.before,he⟩
  exact hs.solution h.range_a hp

/-- A single right-continuous augmented filtration and a single noise, with
the two fields recovered from the same joint limit. -/
theorem CoupledLaw.solutions (h : CoupledLaw R μ δ η ρ) :
    ∃ (X Y : SPDE.Path (Source ρ)) (u v : SPDE.Density (Source ρ)),
      (∀ i, Represents (prob ρ) u (first i ∘ raw ρ)) ∧
      (∀ i, Represents (prob ρ) v (second i ∘ raw ρ)) ∧
      SPDE.Solution h.common μ X u ∧ SPDE.Solution h.common μ Y v := by
  obtain ⟨X,u,hx,_,hu⟩ := h.recover h.left (left_past ρ)
  obtain ⟨Y,v,hy,_,hv⟩ := h.recover h.right (right_past ρ)
  exact ⟨X,Y,u,v,hx,hy,hu,hv⟩

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.left_past
#print axioms Manuscript.Mesh.Coupled.right_past
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.recover
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.solutions

