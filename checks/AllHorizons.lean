import checks.JoinedField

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

lemma PairLaws.full_step (h : PairLaws R μ δ F N ρs ρ V Y) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hp : PastField ℱ F) {u : SPDE.Density Ω} (hu : Reading P ℱ u F)
    (hn : ∀ t w x, 0 ≤ u t w x) : LimitField N μ T u := by
  have hb := h.norm_budget ha hT
  refine ⟨hu.pred,hn,hu.finite,hb.transfer hu.mass,?_⟩
  intro φ hφ
  obtain ⟨I,hi⟩ := (two_processes N ha hT hφ.meas (HalfLine.supNorm_bound hφ) hu hb).1
  exact ⟨I,h.equation ha hT hp hu hφ hi⟩

theorem coherent_solution
    (h : ∀ i, PairLaws R μ δ (A i) N ρs ρ (B i) Y) (ha : a ∈ Ioo (1:ℝ) 2)
    (hp : ∀ i, PastField ℱ (A i)) (hc : Coherent P A) :
    ∃ (X : SPDE.Path Ω) (u : SPDE.Density Ω),
      (∀ i, Represents P u (A i)) ∧ FullField N μ u ∧ SPDE.Solution N μ X u := by
  choose U hu hn using fun i => positiveReading (hp i) ((h i).positive ha)
    (h i).field_meas ((h i).norm_budget ha (Nat.cast_nonneg _)).int
  have hr := joined_rep hc (fun i => (hu i).represents)
  have hf : FullField N μ (joined U) := by
    intro i
    exact (h i).full_step ha (Nat.cast_nonneg _) (hp i)
      ⟨joined_pred (fun i => (hu i).pred),hr i,(hu i).pos⟩
      (fun t w x => hn _ t w x)
  exact ⟨_,_,hr,hf,hf.solution ha⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.PairLaws.full_step
#print axioms Manuscript.Mesh.coherent_solution

