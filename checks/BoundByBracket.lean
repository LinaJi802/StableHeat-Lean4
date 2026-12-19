import checks.SecondOnClock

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

theorem wave_by_bracket (hL : 0 < L) (hh : 0 < h) (ht : T ∈ Icc (0:ℝ) 1) :
    Wave Q₀ ℱ T h (4*L^(a-1)) N₁ := by
  have := W.prob
  obtain ⟨_,h₂,hm,_⟩ := screen_martingale W (ξ := ξ) hL hh ht
  refine ⟨ht.1,hh,fun _ hr => (hm.stronglyAdapted ⟨_,hr⟩).measurable,h₂,?_,?_⟩
  · intro r hr
    rw [second_on_clock W hL hh ht hr]
    have hb : ∀ᵐ q ∂clock Q₀ 0 r, ‖A₁ q‖ ≤ 4*L^(a-1)/h := by
      filter_upwards [ae_mono (clock_sub Q₀ le_rfl hr.2)
        (bracket_formula W (ξ := ξ) hL hh ht)] with q hq
      rw [Real.norm_eq_abs,abs_of_nonneg hq.2.1.1]
      simpa only [p,one_div,inv_inv] using hq.2.1.2
    have hn := norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at hn
    refine (le_abs_self _).trans (hn.trans_eq ?_)
    simp [clock,Measure.real,Measure.prod_prod,← univ_prod_univ,ENNReal.toReal_ofReal hr.1]
  · intro s hs
    exact hm.condExp_ae_eq (i := ⟨s,hs⟩) (j := ⟨T,ht.1,le_rfl⟩) hs.2

end Dyadic

end StableHeat.Growth

#print axioms StableHeat.Growth.Dyadic.wave_by_bracket

