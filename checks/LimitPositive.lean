import checks.VanishLoss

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

theorem PairLaws.positive (h : PairLaws R μ δ F N ρs ρ V Y) (ha : a ∈ Ioo (1:ℝ) 2) :
    ∀ᵐ w ∂P, Positive (F w) := by
  let K := Ici (0 : Lone T)
  have hK : IsClosed K := isClosed_Ici
  have hq (i) : ((ρs i).map V : Measure (Lone T)) K = 1 := by
    rw [ProbabilityMeasure.toMeasure_map,h.field_before,
      Measure.map_apply (sampleField_meas _ _ _ _) hK.measurableSet]
    apply (prob_compl_eq_zero_iff ((sampleField_meas _ _ _ _) hK.measurableSet)).mp
    apply (ae_iff (μ := Q) (p := fun w => sampleField R μ T (δ i) w ∈ K)).mp
    exact (reading_sample R ha (h.cutoff_pos i) μ T).pos.mono
      fun _ hw => (Lp.coeFn_nonneg _).mp hw
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.converge h.field_cont) hK
  simp_rw [hq,limsup_const,ProbabilityMeasure.toMeasure_map,h.field_after,
    Measure.map_apply h.field_meas hK.measurableSet] at he
  have hf : ∀ᵐ w ∂P, F w ∈ K :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (h.field_meas hK.measurableSet)).mpr
      (le_antisymm prob_le_one he))
  exact hf.mono fun _ hw => (Lp.coeFn_nonneg _).mpr hw

open scoped BoundedContinuousFunction

omit [IsProbabilityMeasure P] in
lemma PairLaws.expectations (h : PairLaws R μ δ F N ρs ρ V Y) (g : Lone T →ᵇ ℝ) :
    Tendsto (fun i => ∫ w, g (sampleField R μ T (δ i) w) ∂Q) atTop
      (𝓝 (∫ w, g (F w) ∂P)) := by
  have he := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.converge h.field_cont) g
  have hg := g.continuous.measurable
  rw [ProbabilityMeasure.toMeasure_map,h.field_after,
    integral_map h.field_meas.aemeasurable hg.aestronglyMeasurable] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  rw [ProbabilityMeasure.toMeasure_map,h.field_before,
    integral_map (sampleField_meas _ _ _ _).aemeasurable hg.aestronglyMeasurable]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.PairLaws.positive
#print axioms Manuscript.Mesh.PairLaws.expectations

