import checks.SampleResidual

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

def coordinates {X : Type*} (V : X → Lone T) (Y : X → Measure StableHeat.Mark) (x : X) :=
  (V x,Y x)

/-- Joint weak convergence in an ambient space, with the two component laws specified
    on their own filtered spaces. The filtration of each approximation may be smaller
    than the full sigma field on the ambient space. -/
structure PairLaws (R : Rain a Q ℋ) (μ : SPDE.State) (δ : ℕ → ℝ) (F : Ω → Lone T)
    (N : Noise a P ℱ) (ρs : ℕ → ProbabilityMeasure E) (ρ : ProbabilityMeasure E)
    (V : E → Lone T) (Y : E → Measure StableHeat.Mark) : Prop where
  cutoff_pos : ∀ i, 0 < δ i
  cutoff_limit : Tendsto δ atTop (𝓝[>] 0)
  field_meas : Measurable F
  field_cont : Continuous V
  marks : Vague Y
  converge : Tendsto ρs atTop (𝓝 ρ)
  before : ∀ i, (ρs i : Measure E).map (coordinates V Y) =
    Q.map (coordinates (sampleField R μ T (δ i)) R.N)
  after : (ρ : Measure E).map (coordinates V Y) = P.map (coordinates F N.N)

variable [IsProbabilityMeasure Q]

lemma PairLaws.marks_law (h : PairLaws R μ δ F N ρs ρ V Y) (i) :
    (ρs i : Measure E).map Y = Q.map R.N := by
  have he := congrArg (Measure.map Prod.snd) (h.before i)
  rw [Measure.map_map measurable_snd
      (show Measurable (coordinates V Y) from h.field_cont.measurable.prodMk h.marks.measurable),
    Measure.map_map measurable_snd
      (show Measurable (coordinates (sampleField R μ T (δ i)) R.N) from
        (sampleField_meas _ _ _ _).prodMk R.measurable)] at he
  exact he

lemma PairLaws.loss_law (h : PairLaws R μ δ F N ρs ρ V Y) (hφ : Measurable φ) (l) :
    Tendsto (fun i => (ρs i).map fun x => (V x,cellVector a T l φ (Y x))) atTop
      (𝓝 (ρ.map fun x => (V x,cellVector a T l φ (Y x)))) := by
  exact h.marks.project h.converge h.marks_law h.field_cont (cellVector_meas _ _ _ hφ)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.PairLaws.marks_law
#print axioms Manuscript.Mesh.PairLaws.loss_law

