import checks.SmoothCompactApproximation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

theorem exp_neg_sub_one_side {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x - y| := by
  have hp := sub_nonneg.mpr hxy
  have he := (small_exp hp).2
  have ht : 0 ≤ 1-exp (-(y-x)) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hp))
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg hxy))),
    abs_sub_comm,abs_of_nonneg hp,show exp (-x) - exp (-y) = exp (-x) * (1 - exp (-(y-x))) by
        rw [mul_sub,mul_one,← Real.exp_add]; ring_nf]
  exact (mul_le_of_le_one_left ht (exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans he

theorem exp_neg_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x - y| := by
  rcases le_total x y with h|h
  · exact exp_neg_sub_one_side hx h
  rw [abs_sub_comm,abs_sub_comm x y]
  exact exp_neg_sub_one_side hy h

theorem transform_difference (μ : SPDE.State) (hp : Data φ) (hq : Data ψ)
    {k : ℝ → ℝ} (hk : BB k) (hd : ∀ x, |φ x - ψ x| ≤ k x) :
    |transform φ μ - transform ψ μ| ≤ eval μ k := by
  apply (exp_neg_sub (eval_nn μ hp.nn) (eval_nn μ hq.nn)).trans
  rw [SPDE.eval,SPDE.eval,← integral_sub (bb_integrable _ hp.toBB) (bb_integrable _ hq.toBB),
    ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (bb_integrable _ hk)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hd x)

end Details

end Manuscript

#print axioms Manuscript.Details.exp_neg_sub
#print axioms Manuscript.Details.transform_difference

