import checks.ScreenMartingale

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



lemma epoch_ratio (J : ℕ) (hij : i ≤ j) :
    min (epoch J i) (epoch J j) / √(grid i*grid j) ≤ decayStep^(j-i) := by
  have hi := grid_pos i
  have hj := grid_pos j
  have he : (grid j/grid i)^((1:ℝ)/2) = decayStep^(j-i) := by
    have hx := grid_ratio ((1:ℝ)/2) hij
    rw [grid_succ,grid_succ] at hx
    refine Eq.trans ?_ hx
    congr 1
    field_simp
  rw [min_eq_right (epoch_anti J hij),← he,← sqrt_eq_rpow]
  refine (div_le_div_of_nonneg_right (epoch_le _ _) (by positivity)).trans_eq ?_
  rw [sqrt_mul hi.le,sqrt_div hj.le]
  have h₁ := sqrt_pos_of_pos hi
  have h₂ := sqrt_pos_of_pos hj
  field_simp
  rw [sq_sqrt hj.le]

lemma decay_real (i j : ℕ) :
    decayStep^(max i j-min i j) = (2:ℝ)^(-|(i:ℝ)-j|/2) := by
  rw [decayStep,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),
    one_div (2:ℝ),inv_rpow (by norm_num),← rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  rw [Nat.cast_sub (min_le_max),Nat.cast_max,Nat.cast_min]
  rcases le_total (i:ℝ) j with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

lemma epoch_decay (J i j : ℕ) :
    min (epoch J i) (epoch J j) / √(grid i*grid j) ≤ (2:ℝ)^(-|(i:ℝ)-j|/2) := by
  rw [← decay_real]
  rcases le_total i j with h|h
  · rw [max_eq_right h,min_eq_left h]; exact epoch_ratio J h
  rw [max_eq_left h,min_eq_right h,min_comm,mul_comm]
  exact epoch_ratio J h

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.epoch_ratio
#print axioms StableHeat.Growth.Dyadic.decay_real
#print axioms StableHeat.Growth.Dyadic.epoch_decay

