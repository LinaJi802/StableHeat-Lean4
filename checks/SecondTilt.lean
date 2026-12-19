import checks.TiltedPast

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

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace

variable (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
  (he : 0 < Laplace.start μ η a z h t x)
include q ht hh he
local notation "V₁" => cone a (t+h) x
local notation "X₁" => Laplace.G X Y a 1 h t x
local notation "X₀" => priorG X Y a 1 h t x
local notation "Y₁" => currentExp Y V₁
local notation "Y₀" => previousExp Y V₁
local notation "J₁" => gapJump a X Y ξ ξ' 1 h t x
local notation "K₁" => expJump a Y V₁ ξ'
local notation "E₁" => earlyB X Y ξ ξ' a h t x
local notation "R₁" => earlyChange X Y ξ ξ' a 1 h t x
local notation "P₁" => fiber P X Y μ η a z h t x

variable {σ : Ω → ℝ} (R : Ceiling (fiber P X Y μ η a z h t x) N t s σ
  (G X Y a 1 h t x) (currentExp Y (cone a (t+h) x)) (earlyB X Y ξ ξ' a h t x) B)
local notation "H₁" => localTilt P₁ N t s σ X₁ Y₁ E₁
local notation "D₁" => gainFactor s σ E₁ * R₁
local notation "c₁" => z * Laplace.start μ η a z h t x
include R

omit R in
lemma fiber_start : ∀ᵐ w ∂P₁, c₁ ≤ X₁ 0 w := by
  apply (fiber_model q ht hh he).balance.ac.ae_le
  filter_upwards [H.high.initial,H.low.initial] with w hx hy
  rw [G,hx,hy,Laplace.start,Laplace.score,Laplace.score,mul_div_cancel₀ _ q.positive.ne',div_one]

theorem second_probability : IsProbabilityMeasure H₁ := by
  have : IsProbabilityMeasure P₁ := fiber_prob q ht hh he
  exact (fiber_model q ht hh he).local_prob R (mul_pos q.positive he) (fiber_start q ht hh he)

theorem second_past (hr : r ∈ Icc (0:ℝ) s) (hA : MeasurableSet[ℱ r] A) :
    H₁ A = P₁ A := by
  have : IsProbabilityMeasure P₁ := fiber_prob q ht hh he
  exact (fiber_model q ht hh he).past R (mul_pos q.positive he) (fiber_start q ht hh he) hr hA

theorem second_balance : Balance N H₁ t D₁ := by
  have : IsProbabilityMeasure P₁ := fiber_prob q ht hh he
  exact ((fiber_model q ht hh he).shift R (mul_pos q.positive he)
    (fiber_start q ht hh he)).tilted

theorem second_process {L L₀ : Track Ω} {D J : Fee Ω}
    (hl : Process P N t 1 L L₀ D J) (hd : MarkReal ℱ D) :
    Process H₁ N t D₁ L L₀ (revised 1 D₁ D J) J := by
  have : IsProbabilityMeasure P₁ := fiber_prob q ht hh he
  have := second_probability q ht hh he R
  have h₁ := fiber_process q ht hh he hl hd
  have h₂ := (fiber_model q ht hh he).shift R (mul_pos q.positive he) (fiber_start q ht hh he)
  rw [← revise_twice 1 R₁ D₁]
  exact h₂.process h₁ (revised_test (first_balance N ht.1).meas h₂.balance.meas hd hl.points.mark)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_start
#print axioms StableHeat.Growth.Sampling.Quadratic.second_probability
#print axioms StableHeat.Growth.Sampling.Quadratic.second_past
#print axioms StableHeat.Growth.Sampling.Quadratic.second_balance
#print axioms StableHeat.Growth.Sampling.Quadratic.second_process

