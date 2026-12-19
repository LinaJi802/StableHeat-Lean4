import checks.DeficitRate

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}


omit m in
lemma exact_count_bound (hL : 0 < L) (hd : 0 < δ) (hR : 1/L ≤ R) (hr : 4/δ ≤ R)
    (X Y : Path Ω) (a ξ : ℝ) (J n : ℕ) (w : Ω) :
    (1-exp (-1)) * ((exceptional X Y a ξ J n R w).card : ℝ) ≤
      (∑ i ∈ Finset.range n, (1 - bg Y a L (epoch J (i+1)) (grid (i+1)) ξ w)) +
      ((1-exp (-1))*(δ/4)) * (∑ i ∈ Finset.range n, radiusRatio X Y ξ J (i+1) w) := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => price_bad hL hd hR hr X Y a ξ J (i+1) w)
  rw [← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.sum_add_distrib,← Finset.mul_sum] at h
  exact h

lemma exact_exception_cost {S B K : ℝ} (n : ℕ) (hd : 0 < δ) (hk : 0 < k)
    (hk' : 12*k ≤ δ) (hl : 2*L^(a-1) ≤ k) (hc : 0 ≤ C)
    (he : (1-exp (-1))*K ≤ S + ((1-exp (-1))*(δ/4))*B)
    (hs : S ≤ (2*k+L^(a-1))*n+C+cushion k)
    (hb : B ≤ 2*n+radiusAllowance) : K ≤ δ*n+extraCount δ k C := by
  have h₁ := deficit_slope hd hk' hl
  simp only [p,one_div,inv_inv] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_right half_loss (add_nonneg hc (cushion_nn hk))
  have h₄ := mul_le_mul_of_nonneg_left hb (mul_pos loss_pos
    (show 0 < δ/4 by positivity)).le
  apply le_of_mul_le_mul_left _ loss_pos
  unfold extraCount
  linarith only [he,hs,h₂,h₃,h₄]

end StableHeat.Growth

#print axioms StableHeat.Growth.exact_count_bound
#print axioms StableHeat.Growth.exact_exception_cost

