import checks.BiasRegions

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE Bands
variable (q : Tune) {a h x w : ℝ} {f g : ℝ → ℝ}

lemma split_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hw : 0 ≤ w) :
    w*q.error a w ≤ 2*q.L⁻¹*(low (2-a) q.B w + q.B*high (1-a) q.B w) := by
  rcases hw.eq_or_lt with rfl|hp
  · simp [low,high,q.B_pos.not_gt]
  rcases le_or_gt w q.B with h|h
  · rw [low_eq (sub_pos.mpr ha.2) hp.le h,high,ite_eq_right (not_lt.mpr h),mul_zero,add_zero]
    exact (bias_low q ha hp h).2.2.2
  rw [low,ite_eq_right (show w ∉ Ioc 0 q.B from fun H => h.not_ge H.2),
    high,ite_eq_left h,zero_add,← mul_assoc]
  exact (bias_high q ha h.le).2.2

/-- Weaken the explicit constants only at the interface to the common bound. -/
theorem compensator_uniform (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ 512*q.S a h x f g +
      512*Both.cap a * heatPow a h * (A h x f g*q.error a (A h x f g)) := by
  have hw := A_nn hh hf.nn hg.nn x
  have hc := Both.cap_pos a
  have ht := heatPow_pos a hh
  have he := q.error_nn a hw
  refine (compensator_calculus q ha hh hf hg x).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by norm_num) (q.S_nn a hh hf hg x)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hc.le)
      ht.le) (mul_nonneg hw he)

lemma simplified_calculus (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h)
    (hf : Slice f) (hg : Slice g) (x) :
    q.J a h x f g ≤ 512*q.S a h x f g +
      512*Both.cap a * heatPow a h * (2*q.L⁻¹*(low (2-a) q.B (A h x f g) +
        q.B*high (1-a) q.B (A h x f g))) :=
  (compensator_uniform q ha hh hf hg x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (split_calculus q ha (A_nn hh hf.nn hg.nn _))
    (mul_nonneg (mul_nonneg (by norm_num) (Both.cap_pos _).le) (heatPow_pos _ hh).le)))

end Details

end Manuscript

#print axioms Manuscript.Details.split_calculus
#print axioms Manuscript.Details.compensator_uniform
#print axioms Manuscript.Details.simplified_calculus

