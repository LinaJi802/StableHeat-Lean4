import checks.StripContraction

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
variable [IsProbabilityMeasure P]
variable {U : ℕ → SPDE.Density Ω} {A : ∀ n : ℕ, Ω → Lone n} {i j : ℕ} {B : ∀ n : ℕ, E → Lone n}


abbrev SequenceFields := ∀ n : ℕ, Lone n
abbrev JointRecord := SequenceFields × Measure StableHeat.Mark

def record {X : Type*} (B : ∀ n : ℕ, X → Lone n) (Y : X → Measure StableHeat.Mark)
    (z : X) : JointRecord := (fun i => B i z, Y z)

lemma record_meas {X : Type*} [MeasurableSpace X] {B : ∀ n : ℕ, X → Lone n}
    {Y : X → Measure StableHeat.Mark} (hb : ∀ i, Measurable (B i)) (hy : Measurable Y) :
    Measurable (record B Y) := (show Measurable (fun z i => B i z) from Measurable.of_eval hb).prodMk hy

/-- Joint laws with all integer restrictions recorded simultaneously. -/
structure HorizonLaws (R : Rain a Q ℋ) (μ : SPDE.State) (δ : ℕ → ℝ)
    (A : ∀ n : ℕ, Ω → Lone n) (N : Noise a P ℱ) (ρs : ℕ → ProbabilityMeasure E)
    (ρ : ProbabilityMeasure E) (B : ∀ n : ℕ, E → Lone n)
    (Y : E → Measure StableHeat.Mark) : Prop where
  cutoff_pos : ∀ i, 0 < δ i
  cutoff_limit : Tendsto δ atTop (𝓝[>] 0)
  field_meas : ∀ i, Measurable (A i)
  field_cont : ∀ i, Continuous (B i)
  marks : Vague Y
  converge : Tendsto ρs atTop (𝓝 ρ)
  before : ∀ k, (ρs k : Measure E).map (record B Y) =
    Q.map (record (fun i => sampleField R μ i (δ k)) R.N)
  after : (ρ : Measure E).map (record B Y) = P.map (record A N.N)

lemma record_of_projection {X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {M : Measure X} {L : Measure W} {f : X → JointRecord}
    {g : W → JointRecord} {proj : JointRecord → Z} (hp : Measurable proj)
    (hf : Measurable f) (hg : Measurable g) (h : M.map f = L.map g) :
    M.map (proj ∘ f) = L.map (proj ∘ g) := by
  rw [← Measure.map_map hp hf,h,Measure.map_map hp hg]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.record_meas
#print axioms Manuscript.Mesh.record_of_projection

