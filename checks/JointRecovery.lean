import checks.FamilyExtraction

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

def jointHistory (ι : Type*) [Countable ι] :
    Filtration ℝ (inferInstance : MeasurableSpace (ι → SampleSpace)) :=
  fullHistory (B := familyField) (Y := familyMarks)
    (fun i n => (family_cont i n).measurable) (fun i => (family_vague i).measurable)

def jointIndependent (ρ : ProbabilityMeasure (ι → SampleSpace)) :=
  ∀ i s, 0 ≤ s → Indep (jointHistory ι s) (future s (familyMarks i)) (ρ : Measure (ι → SampleSpace))

def jointRecovered (a : ℝ) (μ : ι → SPDE.State) (ρ : ProbabilityMeasure (ι → SampleSpace)) :=
  let L := (ρ : Measure (ι → SampleSpace))
  ∃ (Z : ι → Noise a L.completion (augment L (jointHistory ι).rightCont))
    (X : ι → SPDE.Path (Aug L)) (u : ι → SPDE.Density (Aug L)), ∀ i,
    (Z i).N = familyMarks i ∘ forget L ∧
    (∀ n, Represents L.completion (u i) (familyField i n ∘ forget L)) ∧
    FullField (Z i) (μ i) (u i) ∧ SPDE.Solution (Z i) (μ i) (X i) (u i)

theorem FamilyLaw.recover (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2)
    (hk : StrictMono κ) (hc : Tendsto (ρs ∘ κ) atTop (𝓝 ρ)) (hi : jointIndependent ρ) :
    jointRecovered a μ ρ := by
  exact family_solution ha (h.coordinate ha hk hc) (jointHistory ι)
    (fullHistory_meas (fun i n => (family_cont i n).measurable)
      (fun i => (family_vague i).measurable)) hi

theorem FamilyLaw.subsequence (h : FamilyLaw R μ δ ρs) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ (κ : ℕ → ℕ) (ρ : ProbabilityMeasure (ι → SampleSpace)), StrictMono κ ∧
      Tendsto (ρs ∘ κ) atTop (𝓝 ρ) ∧
      (jointIndependent ρ → jointRecovered a μ ρ) := by
  obtain ⟨κ,L,hk,hc⟩ := h.extract ha
  exact ⟨κ,L,hk,hc,h.recover ha hk hc⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FamilyLaw.recover
#print axioms Manuscript.Mesh.FamilyLaw.subsequence

