import checks.FamilyReadback
import checks.VagueVector

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {ι : Type*} {Δ : ι → Type*} [m : ∀ i, MeasurableSpace (Δ i)]
  {Q : ∀ i, Measure (Δ i)} {ℋ : ∀ i, Filtration ℝ (m i)}
  {a : ℝ} {μ : ι → SPDE.State} {δ : ι → ℕ → ℝ}
  {R : ∀ i, Rain a (Q i) (ℋ i)} [∀ i, IsProbabilityMeasure (Q i)]
variable [Countable ι] {ρs : ℕ → ProbabilityMeasure (ι → SampleSpace)}
  {ρ : ProbabilityMeasure (ι → SampleSpace)} {κ : ℕ → ℕ}
variable {σ : ℕ → ProbabilityMeasure (ι → JointRecord)}

set_option synthInstance.maxHeartbeats 180000 in
theorem FamilyLaw.adjoin_cells (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : StrictMono κ) (hc : Tendsto (ρs ∘ κ) atTop (𝓝 ρ))
    (T l) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Tendsto (fun k => (ρs (κ k)).map fun z =>
      (z,fun i => cellVector a T l φ (familyMarks i z))) atTop
      (𝓝 (ρ.map fun z => (z,fun i => cellVector a T l φ (familyMarks i z)))) := by
  exact Manuscript.Mesh.adjoin_cells hc family_vague
    (fun i => (h.coordinate ha hk hc i).shared) a T l hφ

set_option synthInstance.maxHeartbeats 180000 in
/-- Proposition 3.1, Step 3. An arbitrary coupling, including finite families.
The auxiliary cell paths are adjoined in law without changing the filtration. -/
theorem RegularRecords.joint_limit (h : RegularRecords R μ δ σ) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure (ι → SampleSpace)), StrictMono κ ∧
      Tendsto (packLaws σ ∘ κ) atTop (𝓝 ρ) ∧
      (∀ k, (packLaws σ (κ k) : Measure (ι → SampleSpace)).map unpackFamily =
        (σ (κ k) : Measure (ι → JointRecord))) ∧
      (∀ i, LimitSamples (R i) (μ i) (δ i ∘ κ) (packLaws σ ∘ κ) ρ
        (familyField i) (familyMarks i)) ∧
      (∀ T l (φ : ℝ → ℝ), Measurable φ →
        Tendsto (fun k => (packLaws σ (κ k)).map fun z =>
          (z,fun i => cellVector a T l φ (familyMarks i z))) atTop
          (𝓝 (ρ.map fun z => (z,fun i => cellVector a T l φ (familyMarks i z))))) ∧
      (jointIndependent ρ → jointRecovered a μ ρ) := by
  obtain ⟨κ,L,hk,hc,hr⟩ := h.laws.subsequence ha
  exact ⟨κ,L,hk,hc,fun _ => h.readback ha _,h.laws.coordinate ha hk hc,
    fun T l _ hφ => h.laws.adjoin_cells ha hk hc T l hφ,hr⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FamilyLaw.adjoin_cells
#print axioms Manuscript.Mesh.RegularRecords.joint_limit

