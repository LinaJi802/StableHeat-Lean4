import checks.StoppedWageCost
import checks.PriceAtDip

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

def K (a : ℝ) := 3*(1+4^a/(a-1))

lemma K_pos (ha : 1 < a) : 0 < K a := by
  have := sub_pos.mpr ha
  unfold K
  positivity

lemma rescale (hr : 0 ≤ r) (hm : 0 < m) :
    K a/m * (r*m)^(1/a) = K a*r^(1/a)*m^(1/a-1) := by
  rw [mul_rpow hr hm.le,rpow_sub hm,rpow_one]
  ring
open Poisson (clockGrid grid_count grid_times crossing grid_bound peak)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Dᵣ" => oscillation a d μ ν τ r

local notation "Vᵣ" => volumeMass a d μ ν τ (fun w => τ w+r)
include H

theorem dip_bound :
    (Q₀).real (smallEnd a d μ ν τ r) ≤ K a*r^(1/a)*m^(1/a-1) := by
  have hh := max_mean R H (endpoint_estimate R H)
  refine (price_at_dip R H hh.int).trans ?_
  rw [← rescale R.length H.pos]
  exact (mul_le_mul_of_nonneg_left hh.le (div_nonneg (by norm_num) H.pos.le)).trans_eq
    (by unfold K; ring)

theorem short_dip :
    Integrable (peak (Iₜ) r) (P₀) ∧
    (Q₀).real {w | Mₜ (τ w+r) w ≤ 3*peak (Iₜ) r w} ≤
        (3/m)*(∫ w, peak (Iₜ) r w ∂P₀) ∧
    (3/m)*(∫ w, peak (Iₜ) r w ∂P₀) ≤ K a/m*(∫ w, Vᵣ w ∂P₀)^(1/a) ∧
    K a/m*(∫ w, Vᵣ w ∂P₀)^(1/a) = K a*r^(1/a)*m^(1/a-1) := by
  have hh := max_mean R H (endpoint_estimate R H)
  have he := real_oscillation R H
  refine ⟨hh.int.congr he.symm,real_price R H hh.int,?_⟩
  rw [integral_congr_ae he,(stopped_volume H R.start R.length R.finish).2]
  refine ⟨?_,rescale R.length H.pos⟩
  exact (mul_le_mul_of_nonneg_left hh.le (div_nonneg (by norm_num) H.pos.le)).trans_eq
    (by unfold K; ring)

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.K_pos
#print axioms StableHeat.Cut.ShortDip.rescale
#print axioms StableHeat.Cut.ShortDip.dip_bound
#print axioms StableHeat.Cut.ShortDip.short_dip

