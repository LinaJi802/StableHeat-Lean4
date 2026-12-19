import checks.GaussianLocalSign

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

lemma outside_zero (hc : p.c = 0) (hx : p.b < |x|) : p.test x = 0 :=
  by simp [test,hx.not_ge,hc]

lemma zero_trace (hc : p.c = 0) : p.g p.b = 0 := by rw [p.splice,hc,zero_mul]

lemma trial_quotient (hc : p.c = 0) :
    cost p.well p.test p.slope / normSq p.test = 1 := by
  have he := p.cost_at_one
  rw [p.zero_trace hc,mul_zero] at he
  rw [sub_eq_zero.mp he,div_self p.sq_positive.ne']

lemma strict_correction (he : Function.Even V)
    (hV : ∀ x ∈ Icc 0 p.b, V x < p.V x) (hx : |x| ≤ p.b) : V x < p.well x := by
  rw [well,ite_eq_left hx]
  have h : V |x| = V x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,he x]
  rw [← h]
  exact hV _ ⟨abs_nonneg x,hx⟩

lemma true_quotient (hc : p.c = 0) (he : Function.Even V) (hB : Form.Bounded V)
    (hV : ∀ x ∈ Icc 0 p.b, V x < p.V x) :
    cost V p.test p.slope / normSq p.test < 1 := by
  have hh (x) : 0 ≤ -p.correction V p.test x := by
    rcases le_or_gt |x| p.b with h|h
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (p.strict_correction he hV h).le) (mul_self_nonneg _))
    simp [correction,p.outside_zero hc h]
  have hi : 0 < ∫ x, -(p.correction V p.test x) ∂m := by
    refine gaussian_pos (p.correction_mem hB p.test_mem).neg hh (p.positive_near.mono ?_)
    intro x hx
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr
      (p.strict_correction he hV hx.1.le)) (mul_pos hx.2 hx.2))
  rw [integral_neg] at hi
  have hj := p.corrected_cost hB
  have hr := p.cost_at_one
  refine lt_of_lt_of_eq (div_lt_div_of_pos_right ?_ p.sq_positive) (p.trial_quotient hc)
  linarith only [hi,hj,hr]

theorem upper_by_rayleigh (G : Shooting.Ground V l) (hc : p.c = 0)
    (he : Function.Even V) (hB : Form.Bounded V) (hV : ∀ x ∈ Icc 0 p.b, V x < p.V x) : l < 1 := by
  have hu := (le_div_iff₀ p.sq_positive).mpr (G.inequality hB he p.test_H1).1
  exact hu.trans_lt (p.true_quotient hc he hB hV)

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.outside_zero
#print axioms Manuscript.Enclosure.Patch.zero_trace
#print axioms Manuscript.Enclosure.Patch.trial_quotient
#print axioms Manuscript.Enclosure.Patch.strict_correction
#print axioms Manuscript.Enclosure.Patch.true_quotient
#print axioms Manuscript.Enclosure.Patch.upper_by_rayleigh
