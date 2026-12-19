import checks.NoiseCovariance

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d h s t r T L K ε δ k x y C : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {D : ℝ → Ω → ℝ} {m₀ : ℝ} {U : Ω → ℝ}


namespace Dyadic
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {z V B ξ j₀ : ℝ} {φ ψ : ℝ → ℝ} {F G : Surface} {J i j : ℕ}



lemma scatter_numeric (hc : 0 < C) : scatter (4*C) decayStep ^ 2 ≤ 32*C := by
  have hd : decayStep ≤ 5/7 := by
    rw [decayStep,← sqrt_eq_rpow]
    exact (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hp := sub_pos.mpr decay_mem.2
  have he : 4*C/(1-decayStep) ≤ 14*C := by
    rw [div_le_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hd hc.le]
  rw [scatter,sq_sqrt (by positivity)]
  linarith only [he]

local notation "Q₀" => shifted P X Y m₀
variable (W : Share H m₀)
local notation "Bⱼ" => endNoise Y u v a L ξ J
local notation "Zⱼ" => noiseArray Y u v a L ξ J
include W

lemma noise_array (hL : 0 < L) : Fluct Q₀ Zⱼ J (4*L^(a-1)) decayStep := by
  refine ⟨fun i hi => end_noise_lp W hL hi,by positivity,decay_mem,?_⟩
  intro i j hij hj
  have hi : i+1 ≤ J := hij.trans_lt hj
  have he := cross_time W (ξ := ξ) hL hj hi
  rw [min_comm,mul_comm (grid (j+1)),mul_div_assoc] at he
  have hr := epoch_ratio J (Nat.add_le_add_right hij 1)
  rw [Nat.add_sub_add_right] at hr
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left hr (by positivity)))

theorem prefix_variance (hL : 0 < L) (hi : i ≤ J) :
    (∫ w, (∑ j ∈ Finset.range i, Bⱼ (j+1) w)^2 ∂Q₀) ≤ 32 * L^(1/p a) * i := by
  let _ := W.prob
  simp only [p,one_div,inv_inv]
  exact ((noise_array W (J := J) (ξ := ξ) hL).variance i hi).2.trans
    (mul_le_mul_of_nonneg_right (scatter_numeric (by positivity)) (by positivity))

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.scatter_numeric
#print axioms StableHeat.Growth.Dyadic.noise_array
#print axioms StableHeat.Growth.Dyadic.prefix_variance

