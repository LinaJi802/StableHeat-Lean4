import checks.ScreenFlow
import checks.DensityOnClock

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


local notation "Q₀" => shifted P X Y m₀
local notation "Mₜ" => capital X Y
variable (W : Share H m₀)

local notation "F₁" => spread a L h ξ
local notation "F₂" => spread a (2*L) h ξ
local notation "R₁" => driftRate a T F₁ u v
local notation "R₂" => driftRate a T F₂ u v
local notation "D₁" => reading Y T F₁
local notation "D₂" => reading Y T F₂
local notation "O₁" => readDensity T F₁ v
local notation "O₂" => readDensity T F₂ v
local notation "N₁" => noisePart D₁ R₁

omit m in
lemma screen_square :
    (fun r w => D₁ r w ^ 2) = D₂ := by
  have he : (fun y => 2 * screenTest a L h ξ y) = screenTest a (2*L) h ξ := by
    funext y
    unfold screenTest
    ring
  funext r
  exact (sensor_square Y T (screenTest a L h ξ) r).trans (by rw [he]; rfl)

include W

lemma screen_signal (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    Signal Q₀ ℱ T D₁ O₁ R₁ ((L*h^(-p a))^(a-1)) :=
  signal W (C := L*h^(-p a)) (screen_flow hL hh a ξ) ht (by positivity)
    (fun r _ => spread_bound hL hh a ξ (T-r))

lemma square_signal (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    Signal Q₀ ℱ T (fun r w => D₁ r w ^ 2) O₂ R₂ ((2*(L*h^(-p a)))^(a-1)) := by
  rw [screen_square,← mul_assoc]
  exact screen_signal W (L := 2*L) (by positivity) hh ht

lemma screen_wave (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    Wave Q₀ ℱ T h (4*L^(a-1)) N₁ := by
  let _ := W.prob
  exact (screen_signal W (ξ := ξ) hL hh ht).wave (square_signal W (ξ := ξ) hL hh ht) hh
    (double_power (C := L*h^(-p a)) H.ha (by positivity)) (scaled_rate H.ha hL hh)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.screen_square
#print axioms StableHeat.Growth.Dyadic.screen_signal
#print axioms StableHeat.Growth.Dyadic.square_signal
#print axioms StableHeat.Growth.Dyadic.screen_wave

