import checks.TrialPair

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a x T b : ℝ} {w u W U : ℝ → ℝ}

theorem trial_differences (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hw : 0 < w 0) (hW : 0 < W 0) (hx : x ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => log (w r / W r))
      ((a-1)*(u x-U x)) (Icc 0 T) x ∧
    HasDerivWithinAt (fun r => u r-U r)
      (2*(w x-W x)+(x-u x-U x)*(u x-U x)) (Icc 0 T) x := by
  have hf := pair_pos h hw hx
  have hg := pair_pos k hW hx
  constructor
  · refine (((h.dw x hx).div (k.dw x hx) hg.ne').log (div_pos hf hg).ne').congr_deriv ?_
    simp only [Pi.div_apply]
    field_simp
    ring
  · refine ((h.du x hx).sub (k.du x hx)).congr_deriv ?_
    ring

lemma trial_order (ha : 1 < a) (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hW : 0 < W 0) (hw : W 0 < w 0) (hx : x ∈ Icc 0 T) :
    W x < w x ∧ U x ≤ u x := by
  have hu : ContinuousOn u (Icc 0 T) := fun t ht => (h.du t ht).continuousWithinAt
  have hv : ContinuousOn U (Icc 0 T) := fun t ht => (k.du t ht).continuousWithinAt
  have hz : ContinuousOn W (Icc 0 T) := fun t ht => (k.dw t ht).continuousWithinAt
  have hd t ht := (trial_differences h k (hW.trans hw) hW (x := t) ht).2
  have he := cooperative (hx.1.trans hx.2) (f := fun t => w t-W t) (g := fun t => u t-U t)
    (A := fun t => (a-1)*(u t-t)) (B := fun t => (a-1)*W t)
    (C := fun _ => 2) (D := fun t => t-u t-U t)
    (fun t ht => ((h.dw t ht).sub (k.dw t ht)).congr_deriv (by ring)) hd
    (sub_nonneg.mpr hw.le) (by simp [h.zero,k.zero])
    (fun t ht => mul_nonneg (sub_pos.mpr ha).le (pair_pos k hW ht).le)
    (fun _ _ => by norm_num) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact ⟨sub_pos.mp ((he x hx).2.2 (sub_pos.mpr hw)),sub_nonneg.mp (he x hx).2.1⟩

theorem trial_strict (ha : 1 < a) (h : TrialPair a T w u) (k : TrialPair a T W U)
    (hW : 0 < W 0) (hw : W 0 < w 0) (hx : x ∈ Ioc 0 T) :
    W x < w x ∧ U x < u x := by
  have ht := Ioc_subset_Icc_self hx
  obtain ⟨hf,hg⟩ := trial_order ha h k hW hw ht
  refine ⟨hf,hg.lt_of_ne ?_⟩
  intro he
  have hd := (trial_differences h k (hW.trans hw) hW ht).2
  have hn := min_deriv_nonpos hx.1 hx.2 (f := fun t => u t-U t)
    (fun t h₁ => by rw [he,sub_self]; exact sub_nonneg.mpr (trial_order ha h k hW hw h₁).2) hd
  rw [he,sub_self,mul_zero,add_zero] at hn
  linarith only [hf,hn]

end Details

end Manuscript

#print axioms Manuscript.Details.trial_differences
#print axioms Manuscript.Details.trial_order
#print axioms Manuscript.Details.trial_strict

