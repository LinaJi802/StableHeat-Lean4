import checks.CappedTests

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

structure LocalTests (Q : Measure Ω) (N : Noise a P ℱ) (T : ℝ) (ρ : Ω × Mark → ℝ≥0∞)
    (τ : Ω → ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω) (n : ℕ) (t x C : ℝ) : Prop where
  alpha : a ∈ Ioo (1:ℝ) 2
  time : T < t
  law : Balance N Q T ρ
  finite : ∀ q, ρ q ≠ ∞
  big : Tested Q N T ρ τ X ξ n
  small : Tested Q N T ρ τ Y ξ' n
  positive : 0 ≤ C
  gap : FloorBefore Q τ (testNow a t x X Y (StableHeat.F a)) ((n:ℝ)+1)⁻¹
  quotient : FloorBefore Q τ (piNow a t x X Y (spatial a C)) 1

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]
variable (H : LocalTests Q N T ρ τ X Y ξ ξ' n t x C)
include H
local notation "φᵘ" => spatial a C
local notation "zᵘ" => piNow a t x X Y φᵘ
local notation "pᵘ" => piPrior a t x X Y φᵘ
local notation "cᵘ" => piCost a t x X Y ξ ξ' φᵘ
local notation "jᵘ" => piMark a t x X Y ξ ξ' φᵘ

lemma LocalTests.pi : StoppedLaw Q N T ρ τ zᵘ pᵘ cᵘ jᵘ := by
  have hi := H.big.difference H.small H.law (spatial_transit H.alpha H.time x H.positive)
  have hj := H.big.difference H.small H.law (profile_transit H.alpha H.time x)
  exact hi.quotient hj H.law (by positivity) H.gap

lemma LocalTests.logPi : StoppedLaw Q N T ρ τ (act log zᵘ) (act log pᵘ)
    (ruleOffset (fun y => 1/y) pᵘ cᵘ) (diffStep log pᵘ jᵘ) :=
  H.pi.logarithm H.law zero_lt_one H.quotient

lemma LocalTests.guard {k : ℝ} (hk : 0 ≤ k) :
    let F := slide a t x (guardTest a k)
    let D := slideOp a t x (guardTest a k)
    StoppedLaw Q N T ρ τ (currentEval Y F) (previousEval Y F) (linOffset a Y F D ξ')
      (shock a F ξ') :=
  H.small.linear H.law (guard_transit H.alpha H.time x hk)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.LocalTests.pi
#print axioms StableHeat.Growth.Sampling.Quadratic.LocalTests.logPi
#print axioms StableHeat.Growth.Sampling.Quadratic.LocalTests.guard

