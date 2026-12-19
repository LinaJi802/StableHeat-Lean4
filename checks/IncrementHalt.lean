import checks.BalanceEndpoint
import checks.OptionalHistory
import checks.DetectionTime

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
open Growth.SourceStop

def sizeRise (I : ℝ → Ω → ℝ) (s t v : ℝ) (w : Ω) := |rise I s t v w|
def waitRise (I : ℝ → Ω → ℝ) (s t r : ℝ) := clipped (sizeRise I s t) r

lemma size_right (hi : IntegralOn R.toNoise (bare R d μ) 3 I) (s t) :
    ∀ᵐ w ∂P, IsRightContinuous (fun v => sizeRise I s t (max v 0) w) := by
  filter_upwards [rise_right (s := s) (t := t) hi] with w hw v
  exact (hw v).abs

lemma wait_bounded (hi : IntegralOn R.toNoise (bare R d μ) 3 I)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (r : ℝ) :
    Bounded ℱ (waitRise I s t r) := by
  let _ := R.toNoise.usual
  let _ := R.toNoise.complete
  refine ⟨?_,clipped_mem _ _⟩
  simp_rw [waitRise,clipped_val]
  refine IsStoppingTime.min ?_ (isStoppingTime_const ℱ 1)
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro v
  let D := ⋃ q : ℚ, ⋃ (_ : (q:ℝ) ∈ Icc 0 1 ∧ (q:ℝ) < v), {w | r < sizeRise I s t q w}
  have hm : MeasurableSet[ℱ v] D := by
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
    exact measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((rise_measurable hi hs hst ht hq.1.1).mono (ℱ.mono hq.2.le) le_rfl))
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm ?_
  filter_upwards [size_right hi s t] with w h
  simp only [D,Set.mem_ofPred_eq,Set.mem_iUnion,detect h,exists_prop]
  exact exists_congr fun _ => and_assoc.symm

omit m [IsProbabilityMeasure P] in
lemma wait_after (hst : s ≤ t) (ht : t ≤ 1) (hr : 0 < r) (I : ℝ → Ω → ℝ) (w : Ω) :
    s ≤ waitRise I s t r w := by
  rw [waitRise,← WithTop.coe_le_coe,clipped_val]
  refine le_min (not_lt.mp ?_) (WithTop.coe_le_coe.mpr (hst.trans ht))
  intro h
  obtain ⟨v,_,hv,hv'⟩ := first_lt.mp h
  simp [sizeRise,rise,min_eq_left hv.le,min_eq_left (hv.le.trans hst),hr.not_gt] at hv'

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.sizeRise
#print axioms Manuscript.Mesh.waitRise
#print axioms Manuscript.Mesh.size_right
#print axioms Manuscript.Mesh.wait_bounded
#print axioms Manuscript.Mesh.wait_after

