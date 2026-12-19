import checks.StoppedMaximalBound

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

open Poisson (clockGrid grid_count grid_times crossing grid_bound peak)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Dᵣ" => oscillation a d μ ν τ r

def smallEnd (a d : ℝ) (μ ν : State) (τ : World → ℝ) (r : ℝ) :=
  {w | excess a d μ ν (τ w+r) w ≤ 3 * oscillation a d μ ν τ r w}

lemma smallEnd_read (d μ ν) :
    MeasurableSet[R.last.stop.measurableSpace] (smallEnd a d μ ν τ r) :=
  measurableSet_le (mass_at R.last d μ ν) (measurable_const.mul (osc_meas R d μ ν))

include H

theorem price_at_dip (hi : Integrable (Dᵣ) (P₀)) :
    (Q₀).real (smallEnd a d μ ν τ r) ≤ (3/m)*(∫ w, Dᵣ w ∂P₀) := by
  have hE := smallEnd_read R d μ ν
  rw [stopped_price H R.last hE,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ H.pos.le
  let E := smallEnd a d μ ν τ r
  have h : (∫ w in E, Mₜ (τ w+r) w ∂P₀) ≤ ∫ w in E, 3 * Dᵣ w ∂P₀ := by
    refine integral_mono_ae ((endpoint H).stopped_int R.last).integrableOn
      (hi.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_mem (R.last.stop.measurableSpace_le _ hE)] with w hw
    exact hw
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (ae_of_all _ (osc_nn a d μ ν τ r))) (by norm_num))

lemma real_price (hi : Integrable (Dᵣ) (P₀)) :
    (Q₀).real {w | Mₜ (τ w+r) w ≤ 3*peak (Iₜ) r w} ≤
      (3/m)*(∫ w, peak (Iₜ) r w ∂P₀) := by
  have he := real_oscillation R H
  have h : {w | Mₜ (τ w+r) w ≤ 3*peak (Iₜ) r w} =ᵐ[Q₀] smallEnd a d μ ν τ r := by
    filter_upwards [(WindowLimit.cut_view H).ac.ae_le he] with w hw
    simp only [smallEnd,mem_ofPred_eq,hw]
  rw [measureReal_congr h,integral_congr_ae he]
  exact price_at_dip R H hi

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.smallEnd_read
#print axioms StableHeat.Cut.ShortDip.price_at_dip
#print axioms StableHeat.Cut.ShortDip.real_price

