import checks.TailByInputPower

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open SPDE.Dynkin
open Function ProbabilityTheory
open ShortDip (Room)
variable {η l u v K a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

theorem ordinary_tail_by_oscillation (ht : t ∈ Icc (0:ℝ) 1) (hu : 2*m ≤ u) :
    (P₀).real {w | u < Mₜ t w} ≤ (8^a*m)*u^(-a) := by
  have hp : 0 < u := lt_of_lt_of_le (mul_pos (by norm_num) H.pos) hu
  have R := flat_room a ht
  have h := ShortDip.max_tail R H (ShortDip.endpoint_estimate R H) (half_pos hp)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (h.trans ?_)
  · filter_upwards [ShortDip.osc_dominates R H] with w hw he
    have hf := (le_abs_self _).trans (hw t ⟨ht.1,le_rfl⟩)
    have h0 : Mₜ 0 w = m := by rw [excess,capital,state_zero,state_zero,H.init]
    rw [ShortDip.changeAt,zero_add,h0] at hf
    change u < Mₜ t w at he
    exact show u/2 < _ from by linarith only [hf,hu,he]
  · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left H.pos.le ht.2)
      (by positivity : 0 ≤ (4:ℝ)^a*(u/2)^(-a))).trans_eq ?_
    rw [div_rpow hp.le (by norm_num : (0:ℝ) ≤ 2),rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul,show (8:ℝ) = 4*2 by norm_num,mul_rpow (by norm_num) (by norm_num)]
    ring

theorem ordinary_tail (ht : t ∈ Icc (0:ℝ) 1) (hu : 2*m ≤ u) :
    (P₀).real {w | u < Mₜ t w} ≤ (8^a*m)*u^(-a) := by
  have hp : 0 < u := lt_of_lt_of_le (mul_pos (by norm_num) H.pos) hu
  refine (rain_tail (Counting.toRain (Cloud.noise a)) H ht hu).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left H.pos.le ht.2)
    (by positivity : 0 ≤ (4:ℝ)^a*(u/2)^(-a))).trans_eq ?_
  rw [div_rpow hp.le (by norm_num : (0:ℝ) ≤ 2),rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul,show (8:ℝ) = 4*2 by norm_num,mul_rpow (by norm_num) (by norm_num)]
  ring

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.ordinary_tail_by_oscillation

#print axioms StableHeat.Cut.Concentration.ordinary_tail

