import checks.DriftScaling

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

include W

/-- The predictable rate on the full tilted clock. Both left limits are
literal left limits, including the one in the denominator. -/
theorem screen_rate (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ q ∂clock Q₀ 0 T,
      0 < leftLim (fun r => Mₜ r q.1) q.2 ∧
      O₁ q = leftLim (fun r => D₁ r q.1) q.2 ∧
      R₁ q = leftLim (fun r => D₁ r q.1) q.2 *
       (L^a * eval (preState Y (q.2,q.1)) (fun y => profile a h ξ T q.2 y ^ a) -
         a * L^(a-1)/leftLim (fun r => Mₜ r q.1) q.2 *
           ∫ x, interaction a (profile a h ξ T q.2) (u q.2 q.1) (v q.2 q.1) x) := by
  let _ := W.prob
  have ha : Q₀ ≪ P := withDensity_absolutelyContinuous _ _
  have hi : clock Q₀ 0 T ≪ clock P 0 T := ha.prod Measure.AbsolutelyContinuous.rfl
  filter_upwards [clock_event (uniform_left W) 0 T,clock_time Q₀ 0 T,
    clock_event (ha.ae_le H.high.cadlag) 0 T,clock_event (ha.ae_le H.low.cadlag) 0 T,
    hi.ae_le (Quadratic.clock_represents (H.high.shrink ht.2) H.ha ht.1),
    hi.ae_le (Quadratic.clock_represents (H.low.shrink ht.2) H.ha ht.1)]
      with q ⟨δ,hd,hδ⟩ hs hx hy hu hv
  refine ⟨hd.trans_le (hδ _ ⟨hs.1,hs.2.trans ht.2⟩).1,?_⟩
  rw [screen_left hy hL hh hs.1,leftLim_eq_of_tendsto (left_cap hx hy hs.1)]
  constructor
  · rw [readDensity,observe,hv.eval]
  rw [driftRate,spread_profile]
  exact actual_drift a hL.le (profile_data hh a ξ T q.2).nn hu hv

theorem screen_cap (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ q ∂clock Q₀ 0 T, |R₁ q| ≤ L^(a-1)/h := by
  rw [← scaled_rate H.ha hL hh]
  exact (screen_signal W hL hh ht).cap

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.screen_rate
#print axioms StableHeat.Growth.Dyadic.screen_cap

