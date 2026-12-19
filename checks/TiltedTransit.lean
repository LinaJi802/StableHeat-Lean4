import checks.ShortShift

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

variable {τ : Ω → ℝ} {U : Path Ω} {ζ : Density Ω} {ν : State}


theorem short_process {L L₀ : Track Ω} {D J : Fee Ω}
    (hT : T ∈ Icc (0:ℝ) t)
    (hl : Process P N T 1 L L₀ D J) (hd : MarkReal ℱ D) :
    Process H₁ N T D₁ L L₀ (revised 1 D₁ D J) J := by
  have : IsProbabilityMeasure P₁ := fiber_prob q ht hh he
  have := second_probability q ht hh he R
  have h₁ := ((fiber_shift q ht hh he).short hT).process hl hd
  have h₂ := (fiber_model q ht hh he).shift R (mul_pos q.positive he) (fiber_start q ht hh he)
  rw [← revise_twice 1 R₁ D₁]
  exact (h₂.short hT).process h₁ (revised_test (first_balance N hT.1).meas h₂.balance.meas hd hl.points.mark)


theorem second_exponential (hT : T ∈ Icc (0:ℝ) t)
    (hc : Cutoff ℱ T τ) (hu : Segment N ν U ζ T) (hf : Transit T f d) :
    StoppedLaw H₁ N T D₁ τ (currentExp U f) (previousExp U f)
      (priorCost a U f d ζ) (expJump a U f ζ) := by
  have hp := short_process q ht hh he R hT (hf.localized hu H.ha hT.1) (hf.rate_mark hu H.ha)
  apply hp.local_law hc
  · apply (second_balance q ht hh he R).ac.ae_le
    filter_upwards [pre_off hu hT.1] with w hw r hr hn
    rw [currentExp,previousExp,hw _ hr hn]
  exact ae_of_all _ fun p _ => rate_offset _ _ _ _ _ _ _

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.short_process
#print axioms StableHeat.Growth.Sampling.Quadratic.second_exponential

