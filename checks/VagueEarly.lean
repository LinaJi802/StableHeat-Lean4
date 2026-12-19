import checks.VagueLaterPositive
import StableHeat.Cloud.Simple

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {E : Type*} [TopologicalSpace E] {Y : E → Measure StableHeat.Mark}
  {ν : Measure StableHeat.Mark} {s : ℝ} {f : TestFamily positiveSize} {x : E}

theorem early_difference (h : FiniteInside positiveSize ν) (hs : 0 ≤ s)
    (f : TestFamily positiveSize) :
    observe f (early s ν) = observe f (later 0 ν) - observe f (later s ν) := by
  have hm : MeasurableSet {p : StableHeat.Mark | p.1 ∈ Ioc 0 s} := measurable_fst measurableSet_Ioc
  unfold observe early later
  rw [← integral_indicator hm,← integral_indicator (after_meas 0),← integral_indicator (after_meas s),
    ← integral_sub ((h.test_integrable f).indicator (after_meas 0))
      ((h.test_integrable f).indicator (after_meas s))]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  by_cases ht : 0 < p.1
  · by_cases hk : s < p.1
    · simp [after,ht,hk,hk.not_ge]
    simp [after,ht,hk,le_of_not_gt hk]
  simp [after,ht,show ¬s < p.1 from fun h => ht (lt_of_le_of_lt hs h)]

theorem Vague.early_at (h : Vague Y) (hs : 0 ≤ s) (hp : ∀ᵐ p ∂Y x, p.1 ≠ s)
    (hq : ∀ᵐ p ∂Y x, p.1 ≠ 0) (f : TestFamily positiveSize) :
    ContinuousAt (fun z => observe f (early s (Y z))) x := by
  simp_rw [fun z => early_difference (h.finite z) hs f]
  exact (h.later_at hq f).sub (h.later_at hp f)

lemma shared_diffuse (a s : ℝ) :
    ∀ᵐ m ∂Counting.shared a, ∀ᵐ p ∂m, p.1 ≠ s := by
  have hm : MeasurableSet {m : Measure StableHeat.Mark | m (Cloud.level s) = 0} :=
    Measure.measurable_coe (Cloud.mlevel s) (measurableSet_singleton _)
  have hz : ∀ᵐ m ∂Counting.shared a, m (Cloud.level s) = 0 :=
    (ae_map_iff cloud_meas.aemeasurable hm).mpr
      (Cloud.absence (Cloud.mlevel _) (Cloud.level_zero a s))
  filter_upwards [hz] with m hh
  simpa [ae_iff,Cloud.level] using hh

theorem Vague.time_tests [MeasurableSpace E] [OpensMeasurableSpace E]
    (h : Vague Y) {P : Measure E} {a : ℝ} (hP : P.map Y = Counting.shared a) (hs : 0 ≤ s) :
    ∀ᵐ z ∂P, ∀ f : TestFamily positiveSize,
      ContinuousAt (fun w => observe f (early s (Y w))) z ∧
      ContinuousAt (fun w => observe f (later s (Y w))) z := by
  have hp (t : ℝ) : ∀ᵐ z ∂P, ∀ᵐ p ∂Y z, p.1 ≠ t :=
    ae_of_ae_map h.measurable.aemeasurable (by rw [hP]; exact shared_diffuse a t)
  filter_upwards [hp 0,hp s] with z h0 ht f
  exact ⟨h.early_at hs ht h0 f,h.later_at ht f⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.early_difference
#print axioms Manuscript.Mesh.Vague.early_at
#print axioms Manuscript.Mesh.shared_diffuse
#print axioms Manuscript.Mesh.Vague.time_tests

