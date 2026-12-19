import checks.ExactOscillation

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

def EndpointEstimate (a d : ℝ) (μ ν : State) (τ : World → ℝ) (r m : ℝ) :=
  ∀ c ≥ 0, ∀ A : Set World, MeasurableSet A →
    c*(∫ w in A, |changeAt a d μ ν τ r w| ∂base a) ≤
      2*(base a).real A + 2*(c^a*(r*m))

open Poisson (clockGrid grid_count grid_times crossing grid_bound peak)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Dᵣ" => oscillation a d μ ν τ r

include H

lemma max_tail (h : EndpointEstimate a d μ ν τ r m) (hx : 0 < x) :
    (P₀).real {w | x < Dᵣ w} ≤ 4^a*x^(-a)*(r*m) := by
  let E := crossing (clockGrid r) (Iₜ) x
  have hm (t) (ht : t ∈ clockGrid r) : Measurable[R.filtration t] (Iₜ t) :=
    change_meas R _ _ _ (grid_times R.length ht)
  have hE : MeasurableSet E := Poisson.crossing_meas (grid_count r) hm x
  have hu : x*(P₀).real E ≤ ∫ w in E, |Iₜ r w| ∂P₀ :=
    grid_bound (grid_count r) ((grid_times R.length).trans Icc_subset_Ici_self)
      hm (change_int R H ⟨R.length,le_rfl⟩)
      (fun _ ht => change_cond R H (grid_times R.length ht)) hx
  have hh := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 4/x by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hx.ne'] at hh
  have hb := h (4/x) (by positivity) E hE
  rw [div_rpow (by norm_num : (0:ℝ) ≤ 4) hx.le,div_eq_mul_inv ((4:ℝ)^a),← rpow_neg hx.le] at hb
  rw [measureReal_congr (osc_hits R H x)]
  change (P₀).real E ≤ _
  linarith only [hh,hb]

theorem max_mean (h : EndpointEstimate a d μ ν τ r m) :
    Budget (P₀) (Dᵣ) ((1+4^a/(a-1))*(r*m)^(1/a)) :=
  Poisson.tail_mean H.ha.1 (by positivity) (mul_nonneg R.length H.pos.le)
    ((osc_meas R _ _ _).mono R.last.stop.measurableSpace_le le_rfl)
    (osc_nn a d μ ν τ r) (fun _ hx => max_tail R H h hx)

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.max_tail
#print axioms StableHeat.Cut.ShortDip.max_mean

