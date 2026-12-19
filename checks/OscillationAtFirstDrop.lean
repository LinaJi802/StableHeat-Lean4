import checks.WindowCatchesDip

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

def fullSwing (a d : ℝ) (μ ν : State) (τ : World → ℝ) (r : ℝ) :=
  peak (changeAt a d μ ν τ) r

def shortEnd (a d : ℝ) (μ ν : State) (τ : World → ℝ) (r : ℝ) :=
  {w | excess a d μ ν (τ w+r) w ≤ 3*fullSwing a d μ ν τ r w}

lemma fullSwing_eq (he : τ ω = σ ω) :
    fullSwing a d μ ν τ r ω = fullSwing a d μ ν σ r ω := by
  simp only [fullSwing,Poisson.peak,changeAt,he]

lemma shortEnd_eq (he : τ ω = σ ω) :
    ω ∈ shortEnd a d μ ν τ r ↔ ω ∈ shortEnd a d μ ν σ r := by
  simp only [shortEnd,mem_ofPred_eq,fullSwing_eq he,he]

include H

lemma debut_swing (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : T+r ≤ 1)
    (hm : MonotoneOn f (Icc 0 T)) :
    fullSwing a d μ ν τ₁ r =ᵐ[P₀] oscillation a d μ ν τ₀ r := by
  refine EventuallyEq.trans ?_ (real_oscillation (dip_room _ _ _ _ _ hT hr ht) H)
  filter_upwards [dip_exact H hT hm] with w hw
  exact fullSwing_eq hw.symm

/-- The continuous-time event has a version in the sigma-field at the shifted stop. -/
lemma shortEnd_version (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : T+r ≤ 1)
    (hm : MonotoneOn f (Icc 0 T)) :
    ∃ A, MeasurableSet[(dip_room a d μ ν f hT hr ht).last.stop.measurableSpace] A ∧
      shortEnd a d μ ν τ₁ r =ᵐ[P₀] A := by
  refine ⟨smallEnd a d μ ν τ₀ r,smallEnd_read (dip_room _ _ _ _ _ hT hr ht) _ _ _,?_⟩
  filter_upwards [dip_exact H hT hm,debut_swing H hT hr ht hm] with w hw hv
  change (Mₜ (τ₁ w+r) w ≤ 3*fullSwing a d μ ν τ₁ r w) ↔
    (Mₜ (τ₀ w+r) w ≤ 3*oscillation a d μ ν τ₀ r w)
  rw [hv,hw]

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.fullSwing_eq
#print axioms StableHeat.Cut.ShortDip.shortEnd_eq
#print axioms StableHeat.Cut.ShortDip.debut_swing
#print axioms StableHeat.Cut.ShortDip.shortEnd_version

