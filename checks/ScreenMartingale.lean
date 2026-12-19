import checks.ScreenBracket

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

open Sampling Function

local notation "A₁" => bracketRate O₁ R₁ R₂

include W

theorem screen_martingale (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    (∀ w, N₁ 0 w = 0) ∧
    (∀ r ∈ Icc 0 T, MemLp (N₁ r) 2 Q₀) ∧
    Martingale (fun s : Icc (0:ℝ) T => N₁ s.val) (Horizon.during ℱ T) Q₀ ∧
    Past ℱ A₁ ∧ Past ℱ (accumulated 0 A₁) ∧
    (∀ w, accumulated 0 A₁ (w,0) = 0) ∧
    (∀ᵐ w ∂Q₀, Scalar 0 T (fun s => accumulated 0 A₁ (w,s)) (fun s => A₁ (w,s)) ∧
        MonotoneOn (fun s => accumulated 0 A₁ (w,s)) (Icc 0 T)) ∧
    Martingale (fun (s : Icc (0:ℝ) T) w =>
      N₁ s.val w ^ 2 - accumulated 0 A₁ (w,s.val)) (Horizon.during ℱ T) Q₀ := by
  let _ := W.prob
  have hd := screen_signal W (ξ := ξ) hL hh ht
  have he := square_signal W (ξ := ξ) hL hh ht
  exact ⟨noise_zero _ _,fun _ hr => hd.noise_lp hr,hd.martingale,hd.bracket_pred he,
    pred_integral (hd.bracket_pred he) 0,acc_start _ _,bracket_paths W hL hh ht,
    hd.square_martingale he⟩

theorem bracket_formula (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ q ∂clock Q₀ 0 T,
      A₁ q = R₂ q - 2 * leftLim (fun r => D₁ r q.1) q.2 * R₁ q ∧
      A₁ q ∈ Icc (0:ℝ) (4*L^(1/p a)/h) ∧ |R₁ q| ≤ L^(1/p a)/h := by
  simp only [p,one_div,inv_inv]
  filter_upwards [screen_rate W (ξ := ξ) hL hh ht,screen_bracket_bounds W (ξ := ξ) hL hh ht,
    screen_cap W (ξ := ξ) hL hh ht] with q he hb hc
  exact ⟨by rw [bracketRate,he.2.1],hb,hc⟩

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.screen_martingale
#print axioms StableHeat.Growth.Dyadic.bracket_formula

