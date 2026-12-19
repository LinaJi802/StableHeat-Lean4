import checks.PointEvaluation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma local_limit {z : ℕ → graph} (hz : WeakLimit z 0) (hb : ∀ n, ‖z n‖ ≤ C) (R : ℝ) :
    Tendsto (fun n => ∫ t in Icc (-R) R, sample (z n) t ^ 2) atTop (𝓝 0) := by
  have he : (∫ _t : ℝ in Icc (-R) R, (0:ℝ)) = 0 := by simp
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 5*C^2)
    (fun n => ((sample_cont _).pow 2).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (sample_bound _ t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hb n) _) (by norm_num))
  filter_upwards with t
  have hd : sample (0:graph) t = 0 := (evaluation t).map_zero
  simpa only [hd,zero_pow (by decide : 2 ≠ 0)] using (pointwise_limit hz t).pow 2

theorem local_tail (p : graph) {R : ℝ} (hR : 0 < R) :
    R^2 * (∫ t in (Icc (-R) R)ᶜ, sample p t ^ 2) ≤ 4 * ‖p‖^2 := by
  have hs := sample_square p
  have hm := sample_moment p
  rw [← integral_const_mul]
  refine (integral_mono_ae ((hs.int.const_mul _).integrableOn)
    (hm.int.integrableOn) ?_).trans ((setIntegral_le_integral hm.int hm.nn).trans hm.le)
  filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
  have hx : R ≤ |t| := le_of_not_ge (fun h => ht (abs_le.mp h))
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hR.le hx 2).trans_eq (sq_abs t)) (sq_nonneg _)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.local_limit
#print axioms Manuscript.Sobolev.local_tail

