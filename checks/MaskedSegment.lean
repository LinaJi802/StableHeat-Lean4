import checks.UnweightedJumps

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma mask_known (hm : Known ℱ F) (he : MeasurableSet[ℱ s] E) (t) :
    Known ℱ (E.indicator (segmentField F s t)) := by
  let _ := predict ℱ
  have hk : MeasurableSet {q : Ω × StableHeat.Mark | s < q.2.1 ∧ q.1 ∈ E} :=
    MeasurableSpace.measurableSet_generateFrom (time_gate he)
  have hv : uncurry (E.indicator (segmentField F s t)) =
      {q : Ω × StableHeat.Mark | s < q.2.1 ∧ q.1 ∈ E}.indicator
        (uncurry (segmentField F s t)) := by
    ext ⟨w,p⟩
    by_cases hh : w ∈ E
    · by_cases hp : s < p.1 <;> simp [hh,hp,uncurry,segmentField]
    simp [hh,uncurry]
  unfold Known
  rw [hv]
  exact Measurable.indicator (hm.segment s t) hk

omit [IsProbabilityMeasure P] in
lemma segment_square (hm : Known ℱ F) (hs : 0 ≤ s)
    (hi : MemLp (uncurry (segmentField F 0 t)) 2 (P.prod (StableHeat.intensity a))) :
    MemLp (uncurry (segmentField F s t)) 2 (P.prod (StableHeat.intensity a)) := by
  refine hi.mono ((hm.segment s t).meas.aestronglyMeasurable) ?_
  filter_upwards with q
  by_cases hp : q.2.1 ∈ Ioc s t
  · have hu : q.2.1 ∈ Ioc 0 t := ⟨hs.trans_lt hp.1,hp.2⟩
    simp [segmentField,uncurry,hp,hu]
  simp [segmentField,uncurry,hp]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.mask_known
#print axioms Manuscript.Mesh.segment_square

