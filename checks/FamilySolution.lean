import checks.SolutionInJointHistory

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
variable {E : Type*} [TopologicalSpace E] [mE : MeasurableSpace E] [OpensMeasurableSpace E]
  {ρs : ℕ → ProbabilityMeasure E} {ρ : ProbabilityMeasure E}
  {B : ι → ∀ n : ℕ, E → Lone n} {Y : ι → E → Measure StableHeat.Mark}

def fullHistory (b : ∀ i n, Measurable (B i n)) (y : ∀ i, Measurable (Y i)) :
    Filtration ℝ mE := ⨆ i, observation (b i) (y i)

omit [TopologicalSpace E] [OpensMeasurableSpace E] in
lemma fullHistory_meas (b : ∀ i n, Measurable (B i n)) (y : ∀ i, Measurable (Y i))
    (i : ι) (s : ℝ) (hs : 0 ≤ s) : Measurable[fullHistory b y s] (historyAt s (B i) (Y i)) := by
  have h : observation (b i) (y i) ≤ fullHistory b y := le_iSup (fun j => observation (b j) (y j)) i
  exact (historyAt_meas (b i) (y i) hs).mono (h s) le_rfl

/-- Simultaneous recovery. Every coordinate can have its own initial state,
approximating law and cutoff sequence. No independence across coordinates is required. -/
theorem family_solution (ha : a ∈ Ioo (1:ℝ) 2)
    (h : ∀ i, LimitSamples (R i) (μ i) (δ i) ρs ρ (B i) (Y i))
    (𝒢 : Filtration ℝ mE)
    (hm : ∀ i s, 0 ≤ s → Measurable[𝒢 s] (historyAt s (B i) (Y i)))
    (hi : ∀ i s, 0 ≤ s → Indep (𝒢 s) (future s (Y i)) (ρ : Measure E)) :
    ∃ (Z : ι → Noise a (ρ : Measure E).completion (augment (ρ : Measure E) 𝒢.rightCont))
      (X : ι → SPDE.Path (Aug (ρ : Measure E))) (u : ι → SPDE.Density (Aug (ρ : Measure E))),
      ∀ i, (Z i).N = Y i ∘ forget (ρ : Measure E) ∧
      (∀ n, Represents (ρ : Measure E).completion (u i) (B i n ∘ forget (ρ : Measure E))) ∧
      FullField (Z i) (μ i) (u i) ∧ SPDE.Solution (Z i) (μ i) (X i) (u i) := by
  choose Z X u hZ using fun i => (h i).in_joint_history ha 𝒢 (hm i) (hi i)
  exact ⟨Z,X,u,hZ⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.fullHistory_meas
#print axioms Manuscript.Mesh.family_solution

