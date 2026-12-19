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

/-- The second moment on every prefix is the integral of the
predictable bracket rate there. -/
theorem second_on_clock (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) T) :
    (∫ w, N₁ r w ^ 2 ∂Q₀) = ∫ q, A₁ q ∂clock Q₀ 0 r := by
  have := W.prob
  obtain ⟨h0,h₂,_,hp,_,ha,_,hm⟩ := screen_martingale W (ξ := ξ) hL hh ht
  have hq : ∀ᵐ q ∂clock Q₀ 0 r, ‖A₁ q‖ ≤ 4*L^(1/p a)/h := by
    filter_upwards [ae_mono (clock_sub Q₀ le_rfl hr.2)
      (bracket_formula W (ξ := ξ) hL hh ht)] with q h
    rw [Real.norm_eq_abs,abs_of_nonneg h.2.1.1]
    exact h.2.1.2
  have hi : Integrable A₁ (clock Q₀ 0 r) := .of_bound hp.meas.aestronglyMeasurable _ hq
  have he := hm.setIntegral_eq (i := ⟨0,le_rfl,ht.1⟩) (j := ⟨r,hr⟩)
      (show (0:ℝ) ≤ r from hr.1) MeasurableSet.univ
  simp only [Measure.restrict_univ,h0,ha,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,integral_zero] at he
  have hu : Integrable (fun w => accumulated 0 A₁ (w,r)) Q₀ := hi.integral_prod_left
  rw [integral_sub (h₂ _ hr).integrable_sq hu] at he
  unfold clock at hi ⊢
  rw [integral_prod _ hi]
  exact sub_eq_zero.mp he.symm

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.second_on_clock

