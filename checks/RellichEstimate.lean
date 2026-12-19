import checks.CompactIntervalEstimate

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

lemma full_estimate (p : graph) (hp : ‖p‖ ≤ 4) {ε R : ℝ} (hR : 0 < R)
    (he : R^2 * ε^2 = 128) :
    ‖value p‖ ^ 2 ≤ (∫ t in Icc (-R) R, sample p t ^ 2) + ε^2/2 := by
  have hu := local_tail p hR
  have hh : (∫ t in (Icc (-R) R)ᶜ, sample p t ^ 2) ≤ ε^2/2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hR 2)
    have h := pow_le_pow_left₀ (norm_nonneg _) hp 2
    linarith only [h,he,hu]
  rw [← flat_square (sample_ae p),
    ← integral_add_compl (measurableSet_Icc (a := -R) (b := R)) (sample_square p).int]
  exact add_le_add le_rfl hh

theorem compact_limit_zero {z : ℕ → graph} (hz : WeakLimit z 0) (hb : ∀ n, ‖z n‖ ≤ 4) :
    Tendsto (fun n => value (z n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R := √(128 / ε^2)
  have hR : 0 < R := by unfold R; positivity
  have he : R^2 * ε^2 = 128 := by
    rw [show R = √(128 / ε^2) from rfl,sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  filter_upwards [(local_limit hz hb R).eventually (gt_mem_nhds
    (show (0:ℝ) < ε^2/2 by positivity))] with n hn
  rw [dist_zero_right]
  nlinarith [full_estimate (z n) (hb n) hR he]

theorem compact_limit {z : ℕ → graph} (hz : WeakLimit z p) (hb : ∀ n, ‖z n‖ ≤ 2)
    (hp : ‖p‖ ≤ 2) : Tendsto (fun n => value (z n)) atTop (𝓝 (value p)) := by
  have hw : WeakLimit (fun n => z n - p) 0 := by
    intro L
    simpa only [map_sub,map_zero,sub_self] using (hz L).sub_const (L p)
  have hi := compact_limit_zero hw (fun n => (norm_sub_le _ _).trans
    (by linarith only [hb n,hp]))
  simpa only [map_sub,sub_add_cancel,zero_add] using hi.add_const (value p)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.full_estimate
#print axioms Manuscript.Sobolev.compact_limit_zero
#print axioms Manuscript.Sobolev.compact_limit

