import checks.TrialVariation

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

open Manuscript.Details
variable {T : ℝ} {w U : ℝ → ℝ}

lemma slope_order (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hw : 0 < w 0) (hW : 0 < W 0) (hx : x ∈ Ioc 0 T)
    (ho : ∀ z ∈ Ioo 0 x, W z < w z) : U x < u x := by
  let A := fun r => r-u r-U r
  let B := fun r => 2*(w r-W r)
  have sub : Icc 0 x ⊆ Icc (0:ℝ) T := Icc_subset_Icc_right hx.2
  have h₁ : ContinuousOn u (Icc 0 x) := fun t ht =>
    (h.du t (sub ht)).continuousWithinAt.mono sub
  have h₂ : ContinuousOn U (Icc 0 x) := fun t ht =>
    (k.du t (sub ht)).continuousWithinAt.mono sub
  have ha : ContinuousOn A (Icc 0 x) := (continuousOn_id.sub h₁).sub h₂
  have hb : ContinuousOn B (Icc 0 x) :=
    continuousOn_const.mul ((show ContinuousOn w (Icc 0 x) from fun t ht =>
      (h.dw t (sub ht)).continuousWithinAt.mono sub).sub (fun t ht =>
        (k.dw t (sub ht)).continuousWithinAt.mono sub))
  have he := variation_of_constants hx.1.le ha hb
    (show ContinuousOn (fun t => u t-U t) (Icc 0 x) from h₁.sub h₂) (fun z hz =>
      (trial_differences h k hw hW (sub (Ioo_subset_Icc_self hz))).2.hasDerivAt
        (Icc_mem_nhds hz.1 (hz.2.trans_le hx.2)))
  rw [h.zero,k.zero,sub_zero,zero_add,integral_Ioc_eq_integral_Ioo] at he
  have hp (t) (ht : t ∈ Ioo 0 x) : 0 < multiplier A t*B t :=
    mul_pos (exp_pos _) (mul_pos (by norm_num) (sub_pos.mpr (ho _ ht)))
  have hi : IntegrableOn (fun t => multiplier A t*B t) (Ioo 0 x) :=
    ((multiplier_cont hx.1.le ha).mul hb).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hr : 0 < ∫ t in Ioo 0 x, multiplier A t*B t := by
    rw [integral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hp t ht).le) hi,
      Measure.restrict_apply' measurableSet_Ioo]
    exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hx.1))
      (measure_mono fun z hz => ⟨mem_support.mpr (hp z hz).ne',hz⟩)
  exact sub_pos.mp (pos_of_mul_pos_right (he.trans_gt hr) (exp_pos _).le)

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.slope_order
