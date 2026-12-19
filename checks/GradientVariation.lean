import checks.NormalVariation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Jump SPDE SPDE.Dynkin
variable {a b c d e h k s t r x y z A D w u v ι j ℓ : ℝ} (q : Tune)

lemma gradient_change (hA : 0 < A) (hw : 0 < w)
    (hx : |y-x| ≤ k) (ht : |w-A| ≤ k) (r s : ℝ) (hr : |r| ≤ d) (hs : |s| ≤ d) :
    |q.grad y w r s - q.grad x A r s| ≤ (8/q.σ A * k)*d := by
  have hp := q.σ_pos hA
  have hd := (abs_nonneg r).trans hr
  have hn := normals_change hp (q.σ_pos hw) hx ((q.width_lip hA.le hw.le).trans ht)
  have h₀ : |ny x (q.σ A)-1| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith only [ny_nn x hp.le, (le_abs_self _).trans (ny_le x (q.σ A))]
  have h₁ : |(ny y (q.σ w)-1)*q.slope w - (ny x (q.σ A)-1)*q.slope A| ≤ 5/q.σ A*k := by
    rw [show (ny y (q.σ w)-1)*q.slope w - (ny x (q.σ A)-1)*q.slope A =
      (ny y (q.σ w)-ny x (q.σ A))*q.slope w +
      (ny x (q.σ A)-1)*(q.slope w-q.slope A) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (q.slope_pos hw.le)]
    apply (add_le_add
      ((mul_le_of_le_one_right (abs_nonneg _) (q.slope_le hw.le)).trans hn.2)
      ((mul_le_of_le_one_left (abs_nonneg _) h₀).trans ((slope_change q hA hw).trans
        (mul_le_mul_of_nonneg_left ht (by positivity))))).trans
    exact le_of_eq (by ring)
  unfold Tune.grad
  rw [add_sub_add_comm,← sub_mul,← sub_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _))).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add hn.1 h₁).trans_eq (by ring)) hd

end Details

end Manuscript

#print axioms Manuscript.Details.gradient_change

