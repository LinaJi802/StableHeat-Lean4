import checks.ConditionalMarkEnergy
import checks.IncrementIsometry
import checks.BareIncrement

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

/-- The conditional variance of the total omitted integral is the exact mark
factor times elapsed time times mass at the beginning of the interval. -/
theorem bare_second (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : IntegralOn R.toNoise (bare R d μ) T I) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (he : MeasurableSet[ℱ s] E) :
    (∫ w in E, (I t w - I s w) ^ 2 ∂P) =
      Cut.err a d * (t-s) * ∫ w in E, wealth R d μ s w ∂P := by
  obtain ⟨X,hx,h⟩ := bare_increment ha hd hi hs hst ht
  have hm := bare_known R d μ
  have heq := event_isometry hx hm he hs hst
    (segment_square hm hs (bare_square R ha hd μ (hs.trans hst)))
  exact (integral_congr_ae (ae_restrict_of_ae (h.mono fun _ hw =>
    congrArg (fun x => x ^ 2) hw))).trans (heq.trans (future_square R ha hd μ hs hst he))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.bare_second

