import checks.HorizonProjections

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


lemma HorizonLaws.coherent (h : HorizonLaws R μ δ A N ρs ρ B Y) (ha : a ∈ Ioo (1:ℝ) 2) :
    Coherent P A := by
  intro i j hij
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  let K : Set (Lone i × Lone j) := {p | p.1 = shorten i p.2}
  have hK : IsClosed K :=
    isClosed_eq continuous_fst ((shorten_contraction hij).continuous.comp continuous_snd)
  obtain ⟨hb,he⟩ := h.two i j
  have hm := (h.field_meas i).prodMk (h.field_meas j)
  have hq (k) : ((ρs k).map (fun z => (B i z, B j z)) : Measure (Lone i × Lone j)) K = 1 := by
    have hm' := (sampleField_meas R μ i (δ k)).prodMk (sampleField_meas R μ j (δ k))
    rw [ProbabilityMeasure.toMeasure_map,hb,Measure.map_apply hm' hK.measurableSet]
    exact (prob_compl_eq_zero_iff (hm' hK.measurableSet)).mp
      (ae_iff.mp (sample_shortens R ha (h.cutoff_pos k) μ hij))
  have hw := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.converge
      ((h.field_cont i).prodMk (h.field_cont j))) hK
  simp_rw [hq,limsup_const,ProbabilityMeasure.toMeasure_map,he,
    Measure.map_apply hm hK.measurableSet] at hw
  have hf : ∀ᵐ w ∂P, A i w = shorten i (A j w) :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (hm hK.measurableSet)).mpr (le_antisymm prob_le_one hw))
  exact hf.mono fun w hx => by rw [hx]; exact shorten_ae hij _

theorem HorizonLaws.solution (h : HorizonLaws R μ δ A N ρs ρ B Y)
    (ha : a ∈ Ioo (1:ℝ) 2) (hp : ∀ i, PastField ℱ (A i)) :
    ∃ (X : SPDE.Path Ω) (u : SPDE.Density Ω),
      (∀ i, Represents P u (A i)) ∧ FullField N μ u ∧ SPDE.Solution N μ X u :=
  coherent_solution h.one ha hp (h.coherent ha)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.HorizonLaws.coherent
#print axioms Manuscript.Mesh.HorizonLaws.solution

