import checks.LogarithmicScale

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! The positive constant is chosen once, before b and h. The last
two filters are nested in the order of the limits in (4.17). -/

theorem limit_lower (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hd : 0 < δ)
    (hc : 0 < C) (D m : ℝ) :
    ∃ c > 0, ∀ᶠ b : ℝ in atTop, c * smallFactor a b <
      limitFloor a C b (period δ b) D (cutoffSize m) m := by
  obtain ⟨c,hc',K,_,h⟩ := gs ha hp hd hc
  let e := exp (-(D*cutoffSize m))
  have he : 0 < e := exp_pos _
  refine ⟨c*e/16,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (exp 1),
    price_small ha hp (show 0 < c*e/8 by positivity) K] with b hb h₃
  obtain ⟨_,hs,_,hi⟩ := h b hb
  have h₁ : c*e*smallFactor a b ≤ entryValue a C b (period δ b) D (cutoffSize m) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs he.le)
    unfold smallFactor exponent
    exact le_of_eq (by ring)
  have h₂ := mul_le_mul_of_nonneg_right (cutoff_gain m)
    (show 0 ≤ entryValue a C b (period δ b) D (cutoffSize m) from mul_nonneg (exp_pos _).le he.le)
  have h₄ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi
    (by norm_num : (0:ℝ) ≤ 20)) (price_pos (large_b hb) a).le).trans h₃
  have h₅ := mul_pos (mul_pos hc' he) (smallFactor_pos (large_b hb) a)
  unfold limitFloor
  linarith only [h₁,h₂,h₄,h₅]

theorem glower_numeric (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hd : 0 < δ)
    (hc : 0 < C) (σ m ε D R L : ℝ) :
    ∃ c > 0, ∀ᶠ b : ℝ in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ),
      c * smallFactor a b <
        meanFloor a C b (period δ b) σ (cutoffSize m) (ell h) (stopError a ε D R L h) m := by
  obtain ⟨c,hc',h⟩ := limit_lower ha hp hd hc σ m
  refine ⟨c,hc',?_⟩
  filter_upwards [h] with b hb
  exact (fixed_limit a C b (period δ b) σ (cutoffSize m) m
    (stopError_zero a ε D R L)).eventually (lt_mem_nhds hb)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.limit_lower
#print axioms StableHeat.Growth.Sampling.glower_numeric

