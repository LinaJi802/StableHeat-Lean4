import checks.VagueTimeRamp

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

theorem timeWeight_limit (h : FiniteInside positiveSize ν)
    (hp : ∀ᵐ p ∂ν, p.1 ≠ s) (f : TestFamily positiveSize) (b : ℝ) :
    Tendsto (fun n => observe (timeWeight f s b n) ν) atTop (𝓝 (observe f (later s ν))) := by
  change Tendsto _ _ (𝓝 (∫ p in after s, f.val p ∂ν))
  rw [← integral_indicator (after_meas s)]
  refine tendsto_integral_of_dominated_convergence (F := fun n => (timeWeight f s b n).val)
    (fun p => ‖f.val p‖) (fun n => (timeWeight f s b n).property.1.measurable.aestronglyMeasurable)
    (h.test_integrable f).norm (fun n => ae_of_all _ fun p => ?_) ?_
  · change ‖timeRamp s b n p * f.val p‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (timeRamp_range _ _ _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (timeRamp_range _ _ _ _).2
  filter_upwards [hp] with p hp'
  apply tendsto_const_nhds.congr'
  filter_upwards [timeRamp_limit s b p hp'] with n hn
  change _ = timeRamp s b n p * f.val p
  rw [hn]
  by_cases he : p ∈ after s <;> simp [he]

lemma timeWeight_bounds (h : FiniteInside positiveSize ν) (hf : ∀ p, 0 ≤ f.val p)
    (s : ℝ) (n : ℕ) :
    observe (timeWeight f s 0 n) ν ≤ observe f (later s ν) ∧
    observe f (later s ν) ≤ observe (timeWeight f s 1 n) ν := by
  unfold observe later
  rw [← integral_indicator (after_meas s)]
  have hi := (h.test_integrable f).indicator (after_meas s)
  constructor
  · refine integral_mono (h.test_integrable _) hi (fun p => ?_)
    change timeRamp s 0 n p * f.val p ≤ _
    by_cases he : p ∈ after s
    · rw [indicator_of_mem he]
      exact mul_le_of_le_one_left (hf p) (timeRamp_range _ _ _ _).2
    have hp : p.1 - s ≤ 0 := sub_nonpos.mpr (le_of_not_gt he)
    rw [indicator_of_notMem he,timeRamp, add_zero,max_eq_left
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp),min_eq_right zero_le_one,zero_mul]
  · refine integral_mono hi (h.test_integrable _) (fun p => ?_)
    change _ ≤ timeRamp s 1 n p * f.val p
    by_cases he : p ∈ after s
    · have hp : 0 ≤ p.1 - s := sub_nonneg.mpr (le_of_lt he)
      rw [indicator_of_mem he,timeRamp,min_eq_left (le_max_of_le_right
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg n) hp))),one_mul]
    rw [indicator_of_notMem he]
    exact mul_nonneg (timeRamp_range _ _ _ _).1 (hf p)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.timeWeight_limit
#print axioms Manuscript.Mesh.timeWeight_bounds

