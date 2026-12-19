import checks.CoupledProkhorov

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


lemma first_law (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ d e) :
    (law R μ d e : Measure Space).map (record first marks) =
      P.map (record (fun i => sampleField R μ i d) R.N) := by
  rw [law_measure,Measure.map_map (record_meas
    (fun i => (first_cont i).measurable) vague.measurable) (draw_meas _ _ _ _)]
  exact Measure.map_congr ((rain_enclosed R ha).mono fun w hw => Prod.ext rfl hw)

/-- Both marginals use exactly the marks read from the first coordinate. -/
lemma second_law (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ d e) :
    (law R μ d e : Measure Space).map (record second marks) =
      P.map (record (fun i => sampleField R μ i e) R.N) := by
  rw [law_measure,Measure.map_map (record_meas
    (fun i => (second_cont i).measurable) vague.measurable) (draw_meas _ _ _ _)]
  exact Measure.map_congr ((rain_enclosed R ha).mono fun w hw => Prod.ext rfl hw)

structure CoupledLaw (R : Rain a P ℱ) (μ : SPDE.State) (δ η : ℕ → ℝ)
    (ρ : ProbabilityMeasure Space) : Prop where
  range_a : a ∈ Ioo (1:ℝ) 2
  left_pos : ∀ n, 0 < δ n
  right_pos : ∀ n, 0 < η n
  left_zero : Tendsto δ atTop (𝓝[>] 0)
  right_zero : Tendsto η atTop (𝓝[>] 0)
  joint_limit : Tendsto (laws R μ δ η) atTop (𝓝 ρ)

theorem CoupledLaw.left (h : CoupledLaw R μ δ η ρ) :
    LimitSamples R μ δ (laws R μ δ η) ρ first marks :=
  ⟨h.left_pos,h.left_zero,first_cont,vague,h.joint_limit,fun _ => first_law R h.range_a ..⟩

theorem CoupledLaw.right (h : CoupledLaw R μ δ η ρ) :
    LimitSamples R μ η (laws R μ δ η) ρ second marks :=
  ⟨h.right_pos,h.right_zero,second_cont,vague,h.joint_limit,fun _ => second_law R h.range_a ..⟩

theorem coupled_extract (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ : SPDE.State)
    (hd : ∀ n, 0 < δ n) (he : ∀ n, 0 < η n)
    (ht : Tendsto δ atTop (𝓝 0)) (hu : Tendsto η atTop (𝓝 0)) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure Space), StrictMono κ ∧
      CoupledLaw R μ (δ ∘ κ) (η ∘ κ) ρ := by
  obtain ⟨κ,ρ,hκ,hw⟩ := extract R ha μ hd he
  refine ⟨κ,ρ,hκ,ha,fun _ => hd _,fun _ => he _,?_,?_,hw⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨ht.comp hκ.tendsto_atTop,.of_forall fun _ => hd _⟩
  exact tendsto_nhdsWithin_iff.mpr ⟨hu.comp hκ.tendsto_atTop,.of_forall fun _ => he _⟩

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.first_law
#print axioms Manuscript.Mesh.Coupled.second_law
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.left
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.right
#print axioms Manuscript.Mesh.Coupled.coupled_extract

