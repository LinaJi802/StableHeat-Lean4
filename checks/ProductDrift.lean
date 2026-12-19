import checks.SurvivalDerivative

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Product rule in the paragraph preceding (4.16).
Here H is the Laplace quotient and g is its predictable drift. -/
variable {j H : ℝ → ℝ} {u : ℝ}

def reward (a C b u s : ℝ) (j H : ℝ → ℝ) (v : ℝ) :=
  weightAt a C b u s j v * H v

def productDrift (a C b u s : ℝ) (j H g : ℝ → ℝ) (v : ℝ) :=
  weightRate a C b u s j v * H v + weightAt a C b u s j v * g v

lemma reward_range (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < C) (hb : 1 < b)
    (hn : ∀ᵐ w ∂volume.restrict (Ioc s v), 0 ≤ j w)
    (hv : v ≤ u) (hH : H v ∈ Icc 0 1) :
    reward a C b u s j H v ∈ Icc 0 1 := by
  have hf := surv_range ha hc (zero_lt_one.trans hb) (sub_nonneg.mpr hv)
  have hg := chi_range (price_pos hb a) hn
  exact ⟨mul_nonneg (mul_nonneg hf.1.le hg.1) hH.1,
    (mul_le_of_le_one_right (mul_nonneg hf.1.le hg.1) hH.2).trans
      ((mul_le_of_le_one_right hf.1.le hg.2).trans hf.2)⟩

lemma product_bound (hb : 1 < b) (hv : v ∈ Ioc (u-L) u)
    (hH : H v ∈ Icc 0 1) (hn : 0 ≤ j v)
    (hg : -(lossRate a C b (u-v))*H v ≤ g v) :
    -lossRateAt a C b L u j v ≤ productDrift a C b u (u-L) j H g v := by
  have hp := price_pos hb a
  have hs : 0 ≤ survival a C b (u-v) := (exp_pos _).le
  have he := le_max_left (0:ℝ) (room (price a b) (u-L) j v)
  have hχ : 0 ≤ chi (price a b) (u-L) j v := he
  have h₁ := mul_le_mul_of_nonneg_left hg (mul_nonneg hs hχ)
  have h₂ := chiRate_bounds hp hn (u-L)
  have h₃ : -(consume j v/price a b) ≤ chiRate (price a b) (u-L) j v * H v :=
    h₂.1.trans ((mul_one _).symm.le.trans (mul_le_mul_of_nonpos_left hH.2 h₂.2))
  have h₄ := mul_le_mul_of_nonneg_left h₃ hs
  unfold lossRateAt windowKernel productDrift weightAt weightRate fadeRate fade
  rw [indicator_of_mem ((kernel_shift _ _).mpr hv)]
  rw [div_eq_mul_inv] at h₄ ⊢
  linarith only [h₁,h₄]

lemma reward_start (a C b L u j H) :
    reward a C b u (u-L) j H (u-L) = survival a C b L * H (u-L) := by
  rw [reward,weightAt,chi_start,mul_one,fade,sub_sub_cancel]

lemma reward_end (a C b s u j H) :
    reward a C b u s j H u = chi (price a b) s j u * H u := by
  simp [reward,weightAt,fade,survival]

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.reward_range
#print axioms StableHeat.Growth.Sampling.product_bound
#print axioms StableHeat.Growth.Sampling.reward_start
#print axioms StableHeat.Growth.Sampling.reward_end

