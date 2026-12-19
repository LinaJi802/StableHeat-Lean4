import checks.ObservedNoise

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

variable {s : ℝ}

/-- Only the prelimit laws are specified. No filtration, future independence,
    past measurability or SPDE is postulated for the limiting record. -/
structure LimitSamples (R : Rain a Q ℋ) (μ : SPDE.State) (δ : ℕ → ℝ)
    (ρs : ℕ → ProbabilityMeasure E) (ρ : ProbabilityMeasure E) (B : ∀ n : ℕ, E → Lone n)
    (Y : E → Measure StableHeat.Mark) : Prop where
  cutoff_pos : ∀ i, 0 < δ i
  cutoff_limit : Tendsto δ atTop (𝓝[>] 0)
  field_cont : ∀ i, Continuous (B i)
  marks : Vague Y
  converge : Tendsto ρs atTop (𝓝 ρ)
  before : ∀ k, (ρs k : Measure E).map (record B Y) =
    Q.map (record (fun i => sampleField R μ i (δ k)) R.N)

lemma LimitSamples.shared (h : LimitSamples R μ δ ρs ρ B Y) (k) :
    (ρs k : Measure E).map Y = Counting.shared a := by
  rw [← R.shared_law]
  exact record_of_projection (measurable_snd (α := SequenceFields) (β := Measure StableHeat.Mark))
    (record_meas (fun i => (h.field_cont i).measurable) h.marks.measurable)
    (record_meas (fun _ => sampleField_meas _ _ _ _) R.measurable) (h.before k)

lemma LimitSamples.split (h : LimitSamples R μ δ ρs ρ B Y)
    (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 ≤ s) (k) :
    splitAtTime s (ρs k : Measure E) (views s B) Y := by
  let U := fun i : ℕ => sampleField R μ i (δ k)
  have hm : ∀ i, Measurable (U i) := fun _ => sampleField_meas _ _ _ _
  have hv := fun i => (h.field_cont i).measurable
  have hp : Measurable (fun z : JointRecord => ((pastRecord s z).1,z.2)) :=
    (pastRecord_meas s).fst.prodMk measurable_snd
  have hg := record_of_projection hp (record_meas hv h.marks.measurable)
    (record_meas hm R.measurable) (h.before k)
  refine (split_transfer s (views_meas _ hv) h.marks.measurable
    (views_meas _ hm) R.measurable hg).mpr (split_of_past R hs ?_)
  exact @Measurable.of_eval Δ ℕ (fun i => Lone i) (ℋ s) _ (views s U) fun i => past_sample R ha (h.cutoff_pos k) μ i s hs

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.LimitSamples.shared
#print axioms Manuscript.Mesh.LimitSamples.split

