import checks.RatioHolder

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Jensen for negative powers from the supporting line at b.
This also works if the actual mean is strictly below b. -/

lemma power_line (hk : 0 ≤ k) (hb : 0 < b) (hx : 0 < x) :
    b^(-k)*(1+k) - (b^(-k)*k/b) * x ≤ x^(-k) := by
  have h₁ : 1+k-k*(x/b) ≤ (x/b)^(-k) := by
    have h := log_le_sub_one_of_pos (div_pos hx hb)
    rw [rpow_def_of_pos (div_pos hx hb)]
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left h hk]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hb.le (-k))
  rw [← mul_rpow hb.le (div_nonneg hx.le hb.le),mul_div_cancel₀ _ hb.ne'] at h₂
  exact le_trans (le_of_eq (by ring)) h₂

lemma weighted_below (S : Scene f g) (hv : Data V) (he : D = spread V f g) (hD : 0 < D)
    {A B : ℝ → ℝ} (ha : Data (fun y => V y * A y)) (ht : Data B)
    (hk : 0 ≤ k) (hb : 0 < b) (hm : PiD D V f g A ≤ b)
    (hn : ∀ y, 0 < A y) (hl : ∀ y, A y^(-k) ≤ B y) :
    b^(-k) ≤ PiD D V f g B := by
  obtain ⟨hi,hu⟩ := excess_int S hv
  have hj := weighted_integrable S ha
  have hB := weighted_integrable S (prod_data hv ht)
  let c := b^(-k)*(1+k)
  let d := b^(-k)*k/b
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ : c - d * PiD D V f g A ≤ PiD D V f g B := by
    have h₂ : (∫ y, c * excess V f g y - d * (excess V f g y * A y)) ≤
        ∫ y, excess V f g y*B y := by
      refine integral_mono_ae ((hi.const_mul c).sub (hj.const_mul d)) hB ?_
      filter_upwards [excess_nn S hv] with y hy
      have hv' : c-d*A y ≤ B y := (power_line hk hb (hn y)).trans (hl y)
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hv' hy)
    rw [integral_sub (hi.const_mul _) (hj.const_mul _),integral_const_mul,
      integral_const_mul,hu,← he] at h₂
    rw [PiD,PiD,le_div_iff₀ hD,sub_mul,mul_assoc d,div_mul_cancel₀ _ hD.ne']
    exact h₂
  refine le_trans ?_ h₁
  have h₃ : c - d*b = b^(-k) := by
    unfold c d
    rw [div_mul_cancel₀ _ hb.ne']
    ring
  exact h₃.ge.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hm hd) _)

lemma centered_data (hv : Data V) (r x) : Data (fun y => V (coord r x y)) := by
  obtain ⟨C,h⟩ := hv.bound
  exact ⟨⟨hv.meas.comp (coord_meas r x),C,fun _ => h _⟩,fun _ => hv.nn _⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.power_line
#print axioms StableHeat.Growth.Sampling.weighted_below

