import checks.MaskedSegment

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

lemma event_isometry (hi : Poisson.IsIntegral N False s t (segmentField F s t) X)
    (hm : Known ℱ F) (he : MeasurableSet[ℱ s] E) (hs : 0 ≤ s) (ht : s ≤ t)
    (hv : MemLp (uncurry (segmentField F s t)) 2 (P.prod (StableHeat.intensity a))) :
    (∫ w in E, X w ^ 2 ∂P) =
      ∫ w in E, ∫ p, segmentField F s t w p ^ 2 ∂StableHeat.intensity a ∂P := by
  classical
  have hk := mask_known hm he t
  have hu : MemLp (uncurry (E.indicator (segmentField F s t))) 2
      (P.prod (StableHeat.intensity a)) := by
    refine hv.mono hk.meas.aestronglyMeasurable ?_
    filter_upwards with q
    by_cases hq : q.1 ∈ E <;> simp [uncurry,hq]
  have hq : Poisson.IsIntegral N False s t (E.indicator (segmentField F s t))
      (E.indicator X) := Poisson.IsIntegral.branch E he hi (Poisson.zero N False s t)
  have hi' := local_isometry (hq.localIntegral hk.meas) hs ht hk hu (by
    intro w p hp
    by_cases h : w ∈ E <;> simp [h,segmentField,hp])
  have hv' : Integrable (squareField (E.indicator (segmentField F s t))) (P.prod (StableHeat.intensity a)) := hu.integrable_sq
  rw [integral_prod _ hv'] at hi'
  have h₀ := ℱ.le _ _ he
  rw [← integral_indicator h₀,← integral_indicator h₀]
  refine Eq.trans (integral_congr_ae (ae_of_all _ (fun w => ?_))) (hi'.2.trans
    (integral_congr_ae (ae_of_all _ (fun w => ?_))))
  · by_cases h : w ∈ E <;> simp [h]
  by_cases h : w ∈ E <;> simp [squareField,h]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.event_isometry

