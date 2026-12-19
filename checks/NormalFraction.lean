import checks.SmallDifference

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump
variable {a b c d e h k s t r x y z A D w u v ι : ℝ} (q : Tune)

lemma normal_identity (hb : 0 < b) (hι : |ι| = 1) (D c : ℝ) :
    ny D b*c/(1-ι*nx D b) = c/b*(N D b+ι*D) := by
  have h := (total_increase hb hι D).1
  rw [div_eq_iff h.ne',ny,nx]
  have hp := N_pos D hb
  field_simp
  linear_combination -c * N_sq D b + c * D^2 * sign_sq hι

lemma normal_cap (hb : 0 < b) (hι : |ι| = 1) (D) (hc : 0 ≤ c) (hm : c ≤ 2*b) :
    c/b*(N D b+ι*D) ≤ 2*(b+2*max (ι*D) 0) ∧
      2*(b+2*max (ι*D) 0) ≤ 4*rayK b D ι := by
  have he := N_le D b
  rw [abs_of_pos hb,← sign_abs hι D] at he
  have h₁ : N D b+ι*D ≤ b+2*max (ι*D) 0 := by
    rcases le_total (ι*D) 0 with h|h
    · rw [abs_of_nonpos h] at he
      rw [max_eq_right h]; linarith
    rw [abs_of_nonneg h] at he
    rw [max_eq_left h]; linarith
  have h₂ : 0 ≤ b+2*max (ι*D) 0 := by positivity
  refine ⟨(mul_le_mul_of_nonneg_left h₁ (div_nonneg hc hb.le)).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mpr hm) h₂),?_⟩
  unfold rayK
  linarith

theorem normal_fraction (hA : q.B ≤ A) (hι : |ι| = 1) (hw : 0 ≤ w)
    (hz : 8*rayK (q.σ A) D ι < |z|) :
    let b := q.σ A
    ny D b*q.σ w/(1-ι*nx D b) = q.σ w/b*(N D b+ι*D) ∧
    q.σ w/b*(N D b+ι*D) ≤ 2*(b+2*max (ι*D) 0) ∧
    2*(b+2*max (ι*D) 0) ≤ 4*rayK b D ι ∧ 4*rayK b D ι < |z|/2 := by
  have hb := q.σ_pos (q.B_pos.trans_le hA)
  have hu := normal_cap hb hι D (q.σ_nn hw) (by linarith [q.σ_le hw,q.σ_high hA])
  exact ⟨normal_identity hb hι D _,hu.1,hu.2,by linarith⟩

end Details

end Manuscript

#print axioms Manuscript.Details.normal_identity
#print axioms Manuscript.Details.normal_cap
#print axioms Manuscript.Details.normal_fraction

