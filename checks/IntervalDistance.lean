import checks.TailAtLaunch

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


theorem interval_distance (hR : 0 ≤ R) (x : ℝ) :
    Metric.infDist x (Icc (-R) R) = max (|x|-R) 0 := by
  have hp : -R ≤ R := neg_le_self hR
  refine le_antisymm ?_ (max_le ?_ Metric.infDist_nonneg)
  · by_cases hx : |x| ≤ R
    · rw [Metric.infDist_zero_of_mem (abs_le.mp hx)]
      exact le_max_right _ _
    apply le_trans _ (le_max_left _ _)
    rcases le_total 0 x with hz|hz
    · rw [abs_of_nonneg hz] at hx ⊢
      refine (Metric.infDist_le_dist_of_mem (right_mem_Icc.mpr hp)).trans_eq ?_
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hx))]
    rw [abs_of_nonpos hz] at hx ⊢
    refine (Metric.infDist_le_dist_of_mem (left_mem_Icc.mpr hp)).trans_eq ?_
    rw [Real.dist_eq,abs_of_nonpos (by linarith : x- -R ≤ 0)]
    ring
  rw [Metric.le_infDist (nonempty_Icc.mpr hp)]
  intro y hy
  rw [Real.dist_eq]
  have hu := abs_le.mpr hy
  linarith only [hu,abs_sub_abs_le_abs_sub x y]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.interval_distance

