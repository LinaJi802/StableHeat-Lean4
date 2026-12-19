import checks.ForwardDifference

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

def oscillation (a d : ℝ) (μ ν : State) (τ : World → ℝ) (r : ℝ) (w : World) :=
  sSup ((fun t => |changeAt a d μ ν τ t w|) '' Poisson.clockGrid r)

lemma osc_nn (a d μ ν τ r w) : 0 ≤ oscillation a d μ ν τ r w :=
  Real.sSup_nonneg (by rintro _ ⟨_,_,rfl⟩; exact abs_nonneg _)

open Poisson (clockGrid grid_count grid_times crossing grid_bound peak)
variable (R : Room a τ r)
include R
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "Iₜ" => changeAt a d μ ν τ

local notation "Dᵣ" => oscillation a d μ ν τ r

lemma osc_meas (d μ ν) : Measurable[R.last.stop.measurableSpace] (oscillation a d μ ν τ r) := by
  let _ := R.last.stop.measurableSpace
  apply Measurable.sSup (f := fun t w => |changeAt a d μ ν τ t w|) (grid_count r)
  intro t ht
  have hh := grid_times R.length ht
  exact continuous_abs.measurable.comp ((change_meas R d μ ν hh).mono (R.final_le hh) le_rfl)

include H

omit R in
lemma mass_cadlag : ∀ᵐ w ∂P₀, IsCadlag (fun t => Mₜ (max t 0) w) := by
  filter_upwards [(Joint.regularized H.ha H.hd μ).cadlag,
    (Joint.regularized H.ha H.hd ν).cadlag] with w hu hv
  exact (hu.continuous_comp mass_cont).continuous_comp₂ (hv.continuous_comp mass_cont)
    (φ := fun x y => x-y) continuous_sub

lemma osc_bdd : ∀ᵐ w ∂P₀, BddAbove ((fun t => |Iₜ t w|) '' Icc 0 r) := by
  filter_upwards [mass_cadlag H] with w hw
  obtain ⟨B,hB⟩ := (isBounded_image_of_isCadlag_of_isCompact hw
    (isCompact_Icc (a := 0) (b := 1))).exists_norm_le
  refine ⟨B + |Mₜ (τ w) w|,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  have hh := (R.advance ht).mem w
  have hv := hB _ ⟨τ w+t,hh,rfl⟩
  simp only [max_eq_left hh.1,Real.norm_eq_abs] at hv
  exact (abs_sub _ _).trans (add_le_add_left hv _)

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.osc_nn
#print axioms StableHeat.Cut.ShortDip.osc_meas
#print axioms StableHeat.Cut.ShortDip.mass_cadlag
#print axioms StableHeat.Cut.ShortDip.osc_bdd

