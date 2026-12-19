import checks.GaussianAverages
import StableHeat.Both.Minor

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

open Both

lemma central_minor (hd : |Both.difference f g| < Both.sum f g/2) :
    Both.sum f g/4 ≤ minor f g := by
  rw [abs_lt] at hd
  unfold Both.difference Both.sum at hd
  unfold minor Both.sum
  apply le_min <;> linarith

lemma right_minor (ha : 1 < a) (hf : Slice f) (hg : Slice g)
    (hp : 0 < Both.sum f g) (hd : Both.sum f g/2 ≤ Both.difference f g) :
    (∀ y, keep f g y → f y ≤ g y) ∧ minor f g = bar g ∧
    (∫ y, Both.energy a f g y) ≤ Both.cap a * bar g := by
  have h := (half_pos hp).trans_le hd
  have hm : ∀ y, keep f g y → f y ≤ g y := by
    intro y hy
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      (hy.resolve_left (not_lt_of_ge (hd.trans (le_abs_self _)))) h)
  exact ⟨hm,min_eq_right (sub_pos.mp h).le,energy_side ha hf hg hg fun y hy => by
    rw [abs_of_nonpos (sub_nonpos.mpr (hm y hy))]
    linarith [hf.nn y]⟩

lemma left_minor (ha : 1 < a) (hf : Slice f) (hg : Slice g)
    (hp : 0 < Both.sum f g) (hd : Both.difference f g ≤ -(Both.sum f g/2)) :
    (∀ y, keep f g y → g y ≤ f y) ∧ minor f g = bar f ∧
    (∫ y, Both.energy a f g y) ≤ Both.cap a * bar f := by
  have h := hd.trans_lt (neg_lt_zero.mpr (half_pos hp))
  have hm : ∀ y, keep f g y → g y ≤ f y := by
    intro y hy
    exact sub_nonneg.mp (nonneg_of_mul_nonpos_right
      (hy.resolve_left (not_lt_of_ge (by rw [abs_of_neg h]; linarith))) h)
  exact ⟨hm,min_eq_left (sub_neg.mp h).le,energy_side ha hf hg hf fun y hy => by
    rw [abs_of_nonneg (sub_nonneg.mpr (hm y hy))]
    linarith [hg.nn y]⟩

/-- The three regions above are exhaustive for a positive sum. If the sum
is zero, the total energy bound itself suffices. -/
theorem minor_energy (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    (∫ y, Both.energy a f g y) ≤ 4*Both.cap a*minor f g := by
  have hc := cap_pos a
  have hm := min_nn hf hg
  by_cases he : |Both.difference f g| < Both.sum f g/2
  · refine (energy_total ha hf hg).trans ?_
    have h := mul_le_mul_of_nonneg_left (central_minor he) hc.le
    linarith
  rcases (sum_nn hf hg).eq_or_lt with h|h
  · refine (energy_total ha hf hg).trans ?_
    rw [← h,mul_zero]
    positivity
  suffices hw : (∫ y, Both.energy a f g y) ≤ Both.cap a*minor f g from
    hw.trans (mul_le_mul_of_nonneg_right (by linarith) hm)
  rcases le_abs.mp (le_of_not_gt he) with hd|hd
  · obtain ⟨_,he',hl⟩ := right_minor ha hf hg h hd
    rwa [he']
  obtain ⟨_,he',hl⟩ := left_minor ha hf hg h (by linarith)
  rwa [he']

lemma minor_wj (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g) :
    Wj a f g ≤ 4*Both.cap a*minor f g^(2-a) := by
  have hm := min_nn hf hg
  rw [Wj]
  refine (mul_le_mul_of_nonneg_left (minor_energy ha.1 hf hg)
    (rpow_nonneg (Both.sum_nn hf hg) _)).trans ?_
  rcases hm.eq_or_lt with h|h
  · rw [← h,mul_zero,mul_zero]; exact mul_nonneg (by have := cap_pos a; positivity)
      (rpow_nonneg le_rfl _)
  have he := rpow_le_rpow_of_nonpos h (Both.min_le hf hg) (sub_nonpos.mpr ha.1.le)
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg (by have := cap_pos a; positivity) hm)).trans_eq ?_
  rw [show 2-a = 1-a+1 by ring,rpow_add_one h.ne']
  ring

end Details

end Manuscript

#print axioms Manuscript.Details.central_minor
#print axioms Manuscript.Details.right_minor
#print axioms Manuscript.Details.left_minor
#print axioms Manuscript.Details.minor_energy
#print axioms Manuscript.Details.minor_wj

