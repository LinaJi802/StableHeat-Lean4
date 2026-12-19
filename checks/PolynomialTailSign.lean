import checks.TrialsFromSign

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

open Manuscript.Details
variable (S : Shot a b) (P : StableHeat.Profile a)

open StableHeat.Gap
open scoped ContDiff

lemma continued_eq (x : ℝ) (hx : 10 < |x|) :
    (continued S).test x = S.g 10 * (x^2-1)/99 := by
  simp [continued,Patch.test,hx.not_ge,poly]
  ring

lemma continued_positive (h : S.GoodLower) (x : ℝ) : 0 < (continued S).test x := by
  rcases le_or_gt |x| 10 with hx|hx
  · change 0 < if |x| ≤ (10:ℝ) then S.g |x| else S.g 10/99*poly x
    rw [ite_eq_left hx]
    exact h.2.1 _ ⟨abs_nonneg _,hx⟩
  rw [continued_eq S x hx]
  have hp : 0 < x^2-1 := by nlinarith [sq_abs x]
  exact div_pos (mul_pos (h.2.1 _ ⟨by norm_num,le_rfl⟩) hp) (by norm_num)

lemma downward (h : S.GoodLower) :
    0 < (continued S).drop ∧ S.g 10/99*20 < S.v 10 ∧ -S.v 10 < -(S.g 10/99*20) := by
  change 0 < S.v 10-S.g 10/99*(2*10) ∧ _
  constructor
  · linarith only [h.2.2]
  constructor <;> linarith only [h.2.2]

theorem left_distribution (he : Function.Even P.F) (hb : 0 < b) (h : S.GoodLower)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x) :
    0 ≤ (continued S).pairing P.W f (deriv f) ∧
      ((∃ x, 0 < f x) → 0 < (continued S).pairing P.W f (deriv f)) :=
  (continued S).distribution (profile_bounded P he)
    ((continued S).whole_line (P.W_even he) (trial_lower S P hb h) P.W_pos)
    (continued_positive S h) (downward S h).1 hf hs hn

theorem left_sign (G : Shooting.Ground P.W l) (he : Function.Even P.F)
    (hb : 0 < b) (h : S.GoodLower) : 1 < l :=
  (continued S).lower_by_pairing G (profile_bounded P he) (P.W_even he)
    ((continued S).whole_line (P.W_even he) (trial_lower S P hb h) P.W_pos)
    (continued_positive S h) (downward S h).1

theorem right_sign (G : Shooting.Ground P.W l) (he : Function.Even P.F)
    (ha : 19/10 < a) (hb : 0 < b) (h : S.GoodUpper) : l < 1 := by
  obtain ⟨z,hz,heq,_⟩ := first_zero S h
  refine (stopped S z ⟨hz.1,hz.2.le⟩ heq).upper_by_rayleigh G rfl
    (P.W_even he) (profile_bounded P he) (fun t ht =>
      trial_upper S P ha hb h t ⟨ht.1,le_trans ht.2 hz.2.le⟩)

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.continued_eq
#print axioms Manuscript.Enclosure.continued_positive
#print axioms Manuscript.Enclosure.downward
#print axioms Manuscript.Enclosure.left_distribution
#print axioms Manuscript.Enclosure.left_sign
#print axioms Manuscript.Enclosure.right_sign
