import checks.ConcavityIdentity
import StableHeat.Geometric.Regularize

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Geometric
variable {x y u v ε : ℝ}
variable {B k d L A C z w : ℝ}

lemma one_sided_exp (hu : u ≤ B) (hy : y ≤ u) :
    u-y ≤ exp B * (exp (-y) - exp (-u)) := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (u-y)) (exp_pos (-u)).le
  rw [← exp_add,show u-y + -u = -y by ring] at h₁
  calc
    u-y = exp u * ((u-y)*exp (-u)) := by rw [mul_left_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
    _ ≤ exp B * ((u-y)*exp (-u)) := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu)
      (mul_nonneg (sub_nonneg.mpr hy) (exp_pos _).le)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₁]) (exp_pos _).le

lemma inverse_exp (hu : u ≤ B) (hy : y ≤ B) :
    |u-y| ≤ exp B * |exp (-u) - exp (-y)| := by
  rcases le_total y u with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (exp (-u)),
      abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h)))]
    exact one_sided_exp hu h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg h)))]
  exact one_sided_exp hy h

def expDistance (x y u v : ℝ) := (exp (-u)-exp (-x))^2 + (exp (-v)-exp (-y))^2
def expFactor (B k : ℝ) := B + (1+2*k)*exp (B+1)

lemma bounded_pair (hy : 0 ≤ y) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (hb : y ≤ B) (hk : 0 ≤ k) (h₁ : Geometric.value x y ≤ 2*k)
    (h₂ : Geometric.value u v ≤ 2*k) :
    |Geometric.value u v - Geometric.value x y| ≤
      expFactor B k * (|exp (-u)-exp (-x)| + |exp (-v)-exp (-y)|) := by
  have hB := hy.trans hb
  have hL : B + exp (B+1) ≤ expFactor B k := by
    unfold expFactor
    nlinarith only [mul_nonneg hk (exp_pos (B+1)).le]
  have hK : 2*k * exp (B+1) ≤ expFactor B k := by
    unfold expFactor
    linarith only [hB,exp_pos (B+1)]
  by_cases hh : v ≤ B+1
  · have hh₁ := inverse_exp hh (hb.trans (le_add_of_nonneg_right zero_le_one))
    rw [Geometric.value,Geometric.value,
      show exp (-u)*v-exp (-x)*y = (exp (-u)-exp (-x))*y + exp (-u)*(v-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_pos (exp_pos _),mul_add,mul_comm _ y]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (hb.trans ((le_add_of_nonneg_right (exp_pos _).le).trans hL))
        (abs_nonneg _))
      ((mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hu))).trans
        (hh₁.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hB).trans hL)
          (abs_nonneg _))))
  have hy' := hb.trans (lt_add_one B).le
  have ht := one_sided_exp (le_refl (B+1)) hy'
  have hi : 1 ≤ exp (B+1) * |exp (-v) - exp (-y)| := by
    refine le_trans (show 1 ≤ B+1-y by linarith) (ht.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
    rw [abs_sub_comm]
    exact le_trans (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (not_le.mp hh).le)) _)
      (le_abs_self _)
  have ha : |Geometric.value u v - Geometric.value x y| ≤ 2*k :=
    abs_le.mpr ⟨by linarith only [h₁,show 0 ≤ Geometric.value u v from mul_nonneg (exp_pos _).le hv],
      by linarith only [h₂,show 0 ≤ Geometric.value x y from mul_nonneg (exp_pos _).le hy]⟩
  refine ha.trans ((le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 2*k) hi).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul hK (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
    ((by positivity : 0 ≤ 2*k * exp (B+1)).trans hK)

end Details

end Manuscript

#print axioms Manuscript.Details.one_sided_exp
#print axioms Manuscript.Details.inverse_exp
#print axioms Manuscript.Details.bounded_pair

