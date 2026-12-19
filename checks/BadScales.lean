import checks.QuadraticPrefix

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

/-- The quantity A_j, with center ξ, at the start of the j-th step. -/
def scaleBackground (Y : Path Ω) (a ξ : ℝ) (J j : ℕ) (w : Ω) :=
  (grid j)^(-p a) * eval (Y (epoch J j) w) (window (1/32) (grid j) ξ)

omit m in
lemma background_formula (Y : Path Ω) (a ξ : ℝ) (J j : ℕ) (w : Ω) :
    scaleBackground Y a ξ J j w =
      (grid j)^(-p a) * (∫ y, exp (-(y-ξ)^2 / (32*grid j)) ∂(Y (epoch J j) w : Measure ℝ)) := by
  unfold scaleBackground eval
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  rw [window,div_pow,Real.sq_sqrt (grid_pos j).le]
  ring_nf

def exceptional (X Y : Path Ω) (a ξ : ℝ) (J n : ℕ) (R : ℝ) (w : Ω) :=
  (Finset.range n).filter fun i => R <
    max (scaleBackground Y a ξ J (i+1) w) (radiusRatio X Y ξ J (i+1) w)

omit m in
lemma mark_bad (hL : 0 < L) (hd : 0 < δ) (hR : 1/L ≤ R) (hr : 4/δ ≤ R)
    (X Y : Path Ω) (a ξ : ℝ) (J j : ℕ) (w : Ω) :
    (if R < max (scaleBackground Y a ξ J j w) (radiusRatio X Y ξ J j w) then (1:ℝ) else 0) ≤
      2 * (1 - bg Y a L (epoch J j) (grid j) ξ w) + δ/4 * radiusRatio X Y ξ J j w := by
  have hn := radius_nonneg X Y ξ J j w
  have hk : 0 ≤ 1 - bg Y a L (epoch J j) (grid j) ξ w :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (eval_nn _ (screenTest_data a hL (grid_pos _) _).nn)))
  split
  · rename_i he
    rcases lt_max_iff.mp he with h|h
    · have ht : bg Y a L (epoch J j) (grid j) ξ w < 1/2 := by
        by_contra! hu
        have hx := from_screen hL (grid_pos j) hR hu
        unfold scaleBackground at h
        rw [rpow_neg (grid_pos j).le,inv_mul_eq_div,lt_div_iff₀
          (rpow_pos_of_pos (grid_pos j) _)] at h
        exact h.not_ge hx
      exact le_add_of_le_of_nonneg (by linarith only [ht]) (by positivity)
    · have hu := (div_lt_iff₀ hd).mp (hr.trans_lt h)
      exact le_add_of_nonneg_of_le (by positivity) (by nlinarith only [hu])
  · positivity

omit m in
lemma exceptional_le (hL : 0 < L) (hd : 0 < δ) (hR : 1/L ≤ R) (hr : 4/δ ≤ R)
    (X Y : Path Ω) (a ξ : ℝ) (J n : ℕ) (w : Ω) :
    ((exceptional X Y a ξ J n R w).card : ℝ) ≤
      2 * (∑ i ∈ Finset.range n, (1 - bg Y a L (epoch J (i+1)) (grid (i+1)) ξ w)) +
      δ/4 * (∑ i ∈ Finset.range n, radiusRatio X Y ξ J (i+1) w) := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => mark_bad hL hd hR hr X Y a ξ J (i+1) w)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at h
  exact h

end StableHeat.Growth

#print axioms StableHeat.Growth.background_formula
#print axioms StableHeat.Growth.exceptional_le

