import checks.SquareCarrier

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Jump bounds for both the ratio and its logarithm under the new
compensator. The lower endpoint 1 holds on both sides of every jump. -/
variable {m u j : ℝ}

def shift (m u l : ℝ) := l*(u-m)/(1+l)
def logShift (m j : ℝ) := log (m+j) - log m
def correction (m j : ℝ) := j/m - logShift m j

lemma log_shift_bounds (hm : 1 ≤ m) (hu : 1 ≤ m+j) :
    (logShift m j)^2 ≤ j^2 ∧ correction m j ∈ Icc 0 (j^2) := by
  have h₁ := zero_lt_one.trans_le hm
  have h₂ := zero_lt_one.trans_le hu
  have hlo : j/(m+j) ≤ logShift m j := by
    have ht := log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [log_div h₁.ne' h₂.ne'] at ht
    have he : j/(m+j) = 1-m/(m+j) := by field_simp; ring
    rw [he, logShift]
    linarith
  have hhi : logShift m j ≤ j/m := by
    have ht := log_le_sub_one_of_pos (div_pos h₂ h₁)
    rw [log_div h₂.ne' h₁.ne',add_div,div_self h₁.ne'] at ht
    unfold logShift
    linarith
  refine ⟨?_,sub_nonneg.mpr hhi,?_⟩
  · have h : |logShift m j| ≤ |j| := by
      apply abs_le.mpr
      constructor
      · exact ((neg_le_neg (show |j/(m+j)| ≤ |j| by
          rw [abs_div,abs_of_pos h₂]
          exact div_le_self (abs_nonneg _) hu)).trans (neg_abs_le _)).trans hlo
      exact hhi.trans ((le_abs_self _).trans (by
        rw [abs_div,abs_of_pos h₁]
        exact div_le_self (abs_nonneg _) hm))
    exact sq_le_sq.mpr h
  · refine (sub_le_sub_left hlo (j/m)).trans ?_
    rw [show j/m-j/(m+j) = j^2/(m*(m+j)) by field_simp; ring]
    exact div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hm hu)

lemma tilt_range (hb : b ∈ Icc (0:ℝ) 1) (hD : 0 < D) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (hz : 0 ≤ z) : tilt b D v x z ∈ Icc 0 (1+x/D*z) := by
  have hw := boost_bound hD hx hz
  have hn := mul_nonneg hb.1 hw.1
  have hp : 0 ≤ 1+b*boost D x z := by positivity
  exact ⟨mul_nonneg (exp_pos _).le hp, (mul_le_of_le_one_left hp
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv hz)))).trans
      (add_le_add le_rfl ((mul_le_of_le_one_left hw.1 hb.2).trans hw.2))⟩

lemma shift_one (hm : 1 ≤ m) (hu : 1 ≤ u) (hl : 0 ≤ l) :
    1 ≤ m + shift m u l := by
  have hp : 0 < 1+l := by positivity
  rw [shift,← sub_le_iff_le_add',le_div_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left hu hl]

lemma shift_bound (hl : 0 ≤ l) (ht : t ≤ 1+l) (m u) :
    t*(shift m u l)^2 ≤ 2*(u^2+m^2)*quadratic l := by
  have hp : 0 < 1+l := by positivity
  calc
    _ ≤ (1+l)*(shift m u l)^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = (u-m)^2 * quadratic l := by rw [shift,quadratic]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (u+m)]) (quad_nn hl)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.log_shift_bounds
#print axioms StableHeat.Growth.Sampling.tilt_range
#print axioms StableHeat.Growth.Sampling.shift_one
#print axioms StableHeat.Growth.Sampling.shift_bound

