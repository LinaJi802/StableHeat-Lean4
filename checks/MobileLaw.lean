import checks.RelativePanel
import checks.ConeProcess

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {τ : Ω → ℝ} {ρ : Ω × Mark → ℝ≥0∞}
open Joint


variable {b δ : ℝ}
open Laplace
local notation "U₀" => cone a t x
local notation "U₁" => stream a t T x b δ

lemma cone_before (ha : a ∈ Ioo (1:ℝ) 2) (ht : T < t) (x) :
    Transit T (cone a t x) (react a (cone a t x)) := by
  have h := cone_transit ha (sub_pos.mpr ht) T x
  rw [add_sub_cancel] at h
  exact h

lemma LocalTests.mobile [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (H : LocalTests Q N T ρ τ X Y ξ ξ' n t x C) (hb : 0 ≤ b) (hd : 0 < δ) :
    StoppedLaw Q N T ρ τ (relativeNow Y U₀ U₁) (relativePrior Y U₀ U₁)
      (relativeCost a Y ξ' U₀ U₁) (relativeJump a Y ξ' U₀ U₁) := by
  have he := cone_before H.alpha H.time x
  obtain ⟨c,hc,h₀⟩ := H.small.floor he
  exact (H.small.exp (stream_transit H.alpha hb hd H.time x)).quotient
    (H.small.exp he) H.law hc h₀

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cone_before
#print axioms StableHeat.Growth.Sampling.Quadratic.LocalTests.mobile

