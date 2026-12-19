import checks.PredictablePrimitive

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

lemma scaled_spread (a L h ξ s) :
    spread a (2*L) h ξ s = fun y => 2 * spread a L h ξ s y := by
  funext y
  unfold spread screenTest
  rw [P_scale,P_scale]
  ring

include W

lemma screen_bracket_bounds (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ q ∂clock Q₀ 0 T, A₁ q ∈ Icc (0:ℝ) (4*L^(a-1)/h) := by
  let _ := W.prob
  have ha : Q₀ ≪ P := withDensity_absolutelyContinuous _ _
  have hi : clock Q₀ 0 T ≪ clock P 0 T := ha.prod Measure.AbsolutelyContinuous.rfl
  have he := (screen_signal W (ξ := ξ) hL hh ht).bracket_cap (square_signal W hL hh ht)
  filter_upwards [hi.ae_le (H.scene le_rfl ht.2),he] with q hq hb
  refine ⟨?_,(le_abs_self _).trans (hb.trans ?_)⟩
  · rw [bracketRate,driftRate,driftRate,readDensity,scaled_spread]
    exact positive_bracket hq H.ha ((screenTest_data a hL hh ξ).propagate _)
      (spread_bound hL hh a ξ _)
  rw [mul_div_assoc,← scaled_rate H.ha hL hh]
  linarith only [double_power (C := L*h^(-p a)) H.ha (by positivity)]

theorem bracket_paths (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    ∀ᵐ w ∂Q₀, Scalar 0 T (fun s => accumulated 0 A₁ (w,s)) (fun s => A₁ (w,s)) ∧
        MonotoneOn (fun s => accumulated 0 A₁ (w,s)) (Icc 0 T) := by
  let _ := W.prob
  have h₁ := screen_signal W (ξ := ξ) hL hh ht
  have h₂ := square_signal W (ξ := ξ) hL hh ht
  have hi : Integrable A₁ (clock Q₀ 0 T) :=
    .of_bound (h₁.bracket_pred h₂).meas.aestronglyMeasurable _
      (by simp only [Real.norm_eq_abs]; exact h₁.bracket_cap h₂)
  filter_upwards [hi.prod_right_ae,
    Measure.ae_ae_of_ae_prod (screen_bracket_bounds W (ξ := ξ) hL hh ht)] with w hw he
  refine ⟨Scalar.primitive hw ht.1,?_⟩
  intro s hs t ht' hst
  apply sub_nonneg.mp
  dsimp only [accumulated]
  rw [Quadratic.primitive_sub hs.1 hst ht'.2 hw]
  exact integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc hs.1 ht'.2) he).mono fun _ h => h.1)

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.scaled_spread
#print axioms StableHeat.Growth.Dyadic.screen_bracket_bounds
#print axioms StableHeat.Growth.Dyadic.bracket_paths

