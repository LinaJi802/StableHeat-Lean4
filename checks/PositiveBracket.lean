import checks.ScreenRateIdentity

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



lemma pair_twice (g φ) : pair g (fun x => 2 * φ x) = 2 * pair g φ := by
  unfold pair
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

lemma positive_bracket (S : Scene f g) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Data φ) (hb : ∀ y, φ y ≤ C) :
    0 ≤ localDrift a (fun y => 2*φ y) f g - 2*exp (-pair g φ)*localDrift a φ f g := by
  have h₁ : 0 ≤ (2:ℝ)^a - 2 :=
    sub_nonneg.mpr (by simpa using
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha.1.le))
  have h₂ : 0 ≤ 2 - (2:ℝ)^(a-1) :=
    sub_nonneg.mpr (by simpa using
      (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show a-1 ≤ 1 by linarith [ha.2])))
  have hx : 0 ≤ ownTerm a φ g := S.low.pair_nn (fun x => rpow_nonneg (hφ.nn x) _)
  have hy := div_nonneg (interaction_budget S ha.1 hφ hb).1 (mass_gap S)
  rw [scale_drift a (by norm_num : (0:ℝ) ≤ 2) hφ.nn,localDrift,pair_twice,
    show -(2 * pair g φ) = -pair g φ + -pair g φ by ring,exp_add]
  refine (mul_nonneg (sq_nonneg (exp (-pair g φ)))
    (add_nonneg (mul_nonneg h₁ hx) (mul_nonneg h₂ hy))).trans_eq ?_
  ring

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.pair_twice
#print axioms StableHeat.Growth.Dyadic.positive_bracket

