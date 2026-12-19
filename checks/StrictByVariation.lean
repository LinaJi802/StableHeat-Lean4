import checks.OrderedSlopes

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

open Manuscript.Details
variable {T : ℝ} {w U : ℝ → ℝ}

theorem strictly_larger (ha : 1 < a) (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hW : 0 < W 0) (hw : W 0 < w 0) (hx : x ∈ Icc 0 T) : W x < w x := by
  rcases hx.1.eq_or_lt with hz|hz
  · rw [← hz]; exact hw
  by_contra! hn
  have hc : ContinuousOn (fun t => w t-W t) (Icc 0 T) :=
    (show ContinuousOn w (Icc 0 T) from fun t ht => (h.dw t ht).continuousWithinAt).sub
      (fun t ht => (k.dw t ht).continuousWithinAt)
  obtain ⟨z,hz,he,hp⟩ := first_cross hz (hc.mono (Icc_subset_Icc_right hx.2))
    (sub_pos.mpr hw) (sub_nonpos.mpr hn)
  have hzT := hz.2.trans hx.2
  have hh := hW.trans hw
  have hl := strictInc_of_hasDeriv hz.1 (f := fun t => log (w t/W t))
    (fun t ht => ((trial_differences h k hh hW ⟨ht.1,ht.2.trans hzT⟩).1.continuousWithinAt.mono
      (Icc_subset_Icc_right hzT))) (fun t ht =>
      ⟨_,(trial_differences h k hh hW ⟨ht.1.le,ht.2.le.trans hzT⟩).1.hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hzT)),mul_pos (sub_pos.mpr ha)
          (sub_pos.mpr (slope_order h k hh hW ⟨ht.1,ht.2.le.trans hzT⟩
            (fun y hy => sub_pos.mp (hp _ ⟨hy.1.le,hy.2.trans ht.2⟩))))⟩)
  rw [sub_eq_zero.mp he,div_self (pair_pos k hW ⟨hz.1.le,hzT⟩).ne',log_one] at hl
  exact hl.not_ge (log_pos ((one_lt_div hW).mpr hw)).le

theorem strict_order (ha : 1 < a) (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hW : 0 < W 0) (hw : W 0 < w 0) (hx : x ∈ Ioc 0 T) : W x < w x ∧ U x < u x :=
  ⟨strictly_larger ha h k hW hw (Ioc_subset_Icc_self hx),
    slope_order h k (hW.trans hw) hW hx fun _ hy =>
      strictly_larger ha h k hW hw ⟨hy.1.le,hy.2.le.trans hx.2⟩⟩

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.strictly_larger
#print axioms Manuscript.Enclosure.strict_order
