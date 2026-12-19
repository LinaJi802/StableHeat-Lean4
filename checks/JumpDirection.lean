import checks.JumpDefinitions
import checks.BothProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Remainders
open StableHeat
variable {a s τ T h x y D A b δ L r u v z : ℝ} {μ : State} {f g : ℝ → ℝ}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v₀ : Density Ω}
variable (q : Jump.Tune)

lemma weighted_eq (h x : ℝ) (f : ℝ → ℝ) :
    weighted h x f = Bands.av h x f := by
  unfold weighted
  change (∫ y, f y * Statement.kernel h (x-y)) = _
  simp only [Statement.kernel_sub]; rfl

lemma total_eq (h x : ℝ) (f g : ℝ → ℝ) : total h x f g = Bands.A h x f g := by
  rw [total,weighted_eq,weighted_eq]; rfl

lemma diff_eq (h x : ℝ) (f g : ℝ → ℝ) : diff h x f g = Bands.D h x f g := by
  rw [diff,weighted_eq,weighted_eq]; rfl

lemma reach_eq (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : signed a u v ≠ 0) (D b) :
    reach b D (signed a u v) = Jump.reach D b (u-v) := by
  unfold reach Jump.reach direction
  congr 1
  rcases lt_or_gt_of_ne hz with h|h
  · have h₁ : u-v < 0 := lt_of_not_ge fun hh =>
      h.not_ge (sub_nonneg.mpr (Jump.root_mono ha hv (sub_nonneg.mp hh)))
    rw [ite_eq_left h,neg_one_mul]
    rcases lt_or_ge D (0:ℝ) with hd|hd
    · rw [ite_eq_left (mul_pos_of_neg_of_neg hd h₁),abs_of_neg hd,max_eq_left (neg_nonneg.mpr hd.le)]
    rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hd h₁.le)),
      max_eq_right (neg_nonpos.mpr hd)]
  have h₁ : 0 < u-v := lt_of_not_ge fun hh =>
    h.not_ge (sub_nonpos.mpr (Jump.root_mono ha hu (sub_nonpos.mp hh)))
  rw [ite_eq_right (not_lt.mpr h.le),one_mul]
  rcases lt_or_ge (0:ℝ) D with hd|hd
  · rw [ite_eq_left (mul_pos hd h₁),abs_of_pos hd,max_eq_left hd.le]
  rw [ite_eq_right (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hd h₁.le)),max_eq_right hd]

theorem coefficient_eq (ha : 0 < a) (hu : 0 ≤ u) (hv : 0 ≤ v) (D A) :
    coefficient a q.δ q.L D A u v = Jump.coeff a u v * q.multiplier a D A (u-v) := by
  change |signed a u v| ^ a * (_ / _) =
    |signed a u v| ^ a * _
  by_cases hz : signed a u v = 0
  · simp only [hz,abs_zero,Real.zero_rpow ha.ne',zero_mul]
  rw [reach_eq ha hu hv hz]
  rfl

end Remainders

end Manuscript

#print axioms Manuscript.Remainders.reach_eq
#print axioms Manuscript.Remainders.coefficient_eq

