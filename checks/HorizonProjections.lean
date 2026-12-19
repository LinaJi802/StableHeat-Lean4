import checks.HorizonData

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable {U : ℕ → SPDE.Density Ω} {A : ∀ n : ℕ, Ω → Lone n} {i j : ℕ} {B : ∀ n : ℕ, E → Lone n}


lemma HorizonLaws.one (h : HorizonLaws R μ δ A N ρs ρ B Y) (i : ℕ) :
    PairLaws R μ δ (A i) N ρs ρ (B i) Y := by
  have hp : Measurable (fun z : JointRecord => (z.1 i, z.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  have hm := record_meas (fun k => (h.field_cont k).measurable) h.marks.measurable
  exact ⟨h.cutoff_pos,h.cutoff_limit,h.field_meas i,h.field_cont i,h.marks,h.converge,
    fun k => record_of_projection hp hm
      (record_meas (fun _ => sampleField_meas _ _ _ _) R.measurable) (h.before k),
    record_of_projection hp hm (record_meas h.field_meas (noise_meas N)) h.after⟩

lemma HorizonLaws.two (h : HorizonLaws R μ δ A N ρs ρ B Y) (i j : ℕ) :
    (∀ k, (ρs k : Measure E).map (fun z => (B i z,B j z)) =
      Q.map (fun w => (sampleField R μ i (δ k) w, sampleField R μ j (δ k) w))) ∧
    (ρ : Measure E).map (fun z => (B i z,B j z)) = P.map (fun w => (A i w, A j w)) := by
  have hp : Measurable (fun z : JointRecord => (z.1 i, z.1 j)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_fst)
  have hm := record_meas (fun k => (h.field_cont k).measurable) h.marks.measurable
  exact ⟨fun k => record_of_projection hp hm
      (record_meas (fun _ => sampleField_meas _ _ _ _) R.measurable) (h.before k),
    record_of_projection hp hm (record_meas h.field_meas (noise_meas N)) h.after⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.HorizonLaws.one
#print axioms Manuscript.Mesh.HorizonLaws.two

