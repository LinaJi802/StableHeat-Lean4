import checks.GaussianContinuity
import StableHeat.Gap.Dini

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)

lemma upper_of_bound (hg : Tendsto g (𝓝[>] s) (𝓝 c))
    (hf : ∀ ε > 0, ∀ᶠ t in 𝓝[>] s, (f t - f s)/(t-s) ≤ g t + ε) :
    Gap.Upper f s c := by
  refine ⟨fun t => max c ((f t - f s)/(t-s)),?_,Eventually.of_forall fun _ => le_max_right _ _⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg.eventually (gt_mem_nhds
    (lt_add_of_pos_right c (half_pos hε)))] with t ht ht'
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _)),sub_lt_iff_lt_add,max_lt_iff]
  exact ⟨lt_add_of_pos_left _ hε, by linarith only [ht,ht']⟩

namespace Killed
variable (U : Killed a 1 u)
include U

lemma upper (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) (hs : 1 ≤ s) :
    Gap.Upper (energy u) s (-(2*Lambda a/s)*energy u s) :=
  upper_of_bound (U.slope_limit ha hw hs)
    (fun _ hε => (U.restrict hs).energy_slope ha (zero_lt_one.trans_le hs)
      (U.state_mem hw hs) hε)

theorem energy_decay (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) (ht : 1 ≤ t) :
    t^(2*Lambda a) * energy u t ≤ energy u 1 := by
  have he := Gap.decay_of_upper (d:=2*Lambda a) zero_lt_one ht
    ((U.energy_cont hw).mono Icc_subset_Ici_self) (fun _ hs => U.upper ha hw hs.1)
  simpa only [one_rpow,one_mul] using he

theorem norm_decay (ha : a ∈ Ioo (1:ℝ) 2) (hw : Width d D u) (ht : 1 ≤ t) :
    √(energy u t) ≤ t^(-Lambda a) * √(energy u 1) := by
  have hp := zero_lt_one.trans_le ht
  have hh := sqrt_le_sqrt (U.energy_decay ha hw ht)
  have he : t ^ (2*Lambda a) = (t^Lambda a)^2 := by
    rw [sq,← Real.rpow_add hp,two_mul]
  rw [he,Real.sqrt_mul (sq_nonneg _),sqrt_sq (rpow_nonneg hp.le _)] at hh
  rw [rpow_neg hp.le,le_inv_mul_iff₀ (rpow_pos_of_pos hp _)]
  exact hh

end Killed

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.upper_of_bound
#print axioms Manuscript.LinearEstimate.Killed.upper
#print axioms Manuscript.LinearEstimate.Killed.energy_decay
#print axioms Manuscript.LinearEstimate.Killed.norm_decay

