import checks.ScaleDecay
import checks.BoundByBracket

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



/-- Bⱼ at the terminal time tⱼ. -/
def endNoise (Y : Path Ω) (u v : Density Ω) (a L ξ : ℝ) (J j : ℕ) : Ω → ℝ :=
  let F := spread a L (grid j) ξ
  let T := epoch J j
  noisePart (reading Y T F) (driftRate a T F u v) T

/-- The array starts with B₁ at index zero. -/
def noiseArray (Y : Path Ω) (u v : Density Ω) (a L ξ : ℝ) (J i : ℕ) :=
  endNoise Y u v a L ξ J (i+1)

local notation "Q₀" => shifted P X Y m₀
variable (W : Share H m₀)
local notation "Bⱼ" => endNoise Y u v a L ξ J
local notation "Zⱼ" => noiseArray Y u v a L ξ J
include W

lemma end_noise_meas (hL : 0 < L) (hj : j ≤ J) : Measurable (Bⱼ j) :=
  ((wave_by_bracket W (ξ := ξ) hL (grid_pos j) (epoch_mem hj)).read _ ⟨epoch_nn hj,le_rfl⟩).mono
    (ℱ.le _) le_rfl

lemma end_noise_lp (hL : 0 < L) (hj : j ≤ J) : MemLp (Bⱼ j) 2 Q₀ :=
  (wave_by_bracket W (ξ := ξ) hL (grid_pos j) (epoch_mem hj)).lp _ ⟨epoch_nn hj,le_rfl⟩

lemma end_noise_mean (hL : 0 < L) (hj : j ≤ J) : (∫ w, Bⱼ j w ∂Q₀) = 0 := by
  let _ := W.prob
  have he := (screen_signal W (ξ := ξ) hL (grid_pos j) (epoch_mem hj)).noise_law
    le_rfl (epoch_nn hj) le_rfl MeasurableSet.univ
  simp only [Measure.restrict_univ,noise_zero,integral_zero] at he
  exact he.symm

lemma cross_time (hL : 0 < L) (hi : i ≤ J) (hj : j ≤ J) :
    |∫ w, Bⱼ i w * Bⱼ j w ∂Q₀| ≤
      4*L^(a-1)*min (epoch J i) (epoch J j) / √(grid i*grid j) := by
  let _ := W.prob
  have he := (wave_by_bracket W (ξ := ξ) hL (grid_pos i) (epoch_mem hi)).cross
    (wave_by_bracket W (ξ := ξ) hL (grid_pos j) (epoch_mem hj))
  unfold endNoise
  exact he

theorem covariance (hL : 0 < L) (hi : i ≤ J) (hj : j ≤ J) :
    |∫ w, Bⱼ i w * Bⱼ j w ∂Q₀| ≤
      4*L^(1/p a)*min (epoch J i) (epoch J j) / √(grid i*grid j) ∧
    4*L^(1/p a)*min (epoch J i) (epoch J j) / √(grid i*grid j) ≤
      4*L^(1/p a)*2^(-|(i:ℝ)-j|/2) := by
  simp only [p,one_div,inv_inv]
  refine ⟨cross_time W hL hi hj,?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (epoch_decay J i j) (by positivity)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.end_noise_meas
#print axioms StableHeat.Growth.Dyadic.end_noise_lp
#print axioms StableHeat.Growth.Dyadic.end_noise_mean
#print axioms StableHeat.Growth.Dyadic.cross_time
#print axioms StableHeat.Growth.Dyadic.covariance

