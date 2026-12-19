import checks.ReadStoppedMass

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

variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

lemma endpoint : Endpoint P₀ (flow a) Mₜ := by
  refine ⟨H.int zero_le_one,fun t ht => ?_,H.right⟩
  let i : Icc (0:ℝ) 1 := ⟨t,ht⟩
  let j : Icc (0:ℝ) 1 := ⟨1,zero_le_one,le_rfl⟩
  exact H.forward_martingale.2 (show i ≤ j from ht.2)

lemma stopped_mean (hτ : Bounded (flow a) τ) :
    (∫ w, Mₜ (τ w) w ∂P₀) = m := by
  simpa only [setIntegral_univ,H.mean zero_le_one] using
    (endpoint H).mean_event hτ (A := univ) MeasurableSet.univ

lemma stopped_price (hτ : Bounded (flow a) τ) (hA : MeasurableSet[hτ.stop.measurableSpace] A) :
    (Q₀).real A = (∫ w in A, Mₜ (τ w) w ∂P₀)/m := by
  rw [H.weight (hτ.stop.measurableSpace_le _ hA),integral_div,(endpoint H).mean_event hτ hA]

lemma shifted_mean (hτ : Bounded (flow a) τ)
    (hb : ∀ w, τ w+r ≤ 1) :
    ∀ v ∈ Icc 0 r, (∫ w, Mₜ (τ w+v) w ∂P₀) = m :=
  fun _ hv => stopped_mean H (delay hτ hv.1 (fun w => (add_le_add_right hv.2 _).trans (hb w)))

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.endpoint
#print axioms StableHeat.Cut.ShortDip.stopped_mean
#print axioms StableHeat.Cut.ShortDip.stopped_price
#print axioms StableHeat.Cut.ShortDip.shifted_mean

