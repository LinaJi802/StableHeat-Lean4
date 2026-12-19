import checks.FullDipPrice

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

open WindowLimit (avg cutMass cutMass_ae cutChance)
open scoped Manuscript.Mesh
open Manuscript.Mesh (Timeline)


open Poisson (peak)
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
local notation "τ₀" => dip a d μ ν T f
local notation "τ₁" => (fun w => debut T f (fun t => excess a d μ ν t w))

local notation "Δᵣ" => fullSwing a d μ ν τ₁ r
include H

theorem detect_first_drop (hT : 0 ≤ T) (hr : 0 < r) (ht : T+r ≤ 1)
    (hm : MonotoneOn f (Icc 0 T)) (hf : Continuous f) :
    ∀ᵐ w ∂Q₀, cutMass a d μ ν w ∈ WindowLimit.good T r f →
      (∃ s ∈ Icc (0:ℝ) T, Mₜ s w < f s) →
        Mₜ (τ₁ w) w ≤ f (τ₁ w) ∧ f (τ₁ w)/2 ≤ Δᵣ w ∧ w ∈ shortEnd a d μ ν τ₁ r := by
  let R := dip_room a d μ ν f hT hr.le ht
  have hv := WindowLimit.cut_view H
  filter_upwards [hv.ac.ae_le (osc_dominates R H),hv.ac.ae_le hv.agrees,
    H.backed.right,hv.ac.ae_le (dip_exact H hT hm),hv.ac.ae_le (debut_swing H hT hr.le ht hm)]
    with w hd he hw hτ hΔ h₁ h₂
  change τ₀ w = τ₁ w at hτ
  have hs : τ₁ w ∈ Icc 0 T := by
    rw [← hτ]
    exact entry_mem hT ..
  have hh : Mₜ (τ₁ w) w ≤ f (τ₁ w) := by
    rw [← hτ]
    exact entry_touches hw hm hf h₂
  refine ⟨hh,missed_dip hs hr ht hf he h₁ hh ?_⟩
  intro v hv'
  rw [hΔ,← hτ]
  exact hd v hv'

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.detect_first_drop

