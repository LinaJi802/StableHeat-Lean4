import checks.FamilyJumps

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

variable (D₀ : Family Q N T ρ s σ E ζ V V₀ L B)
include D₀

local notation "Iᵍ" => multiplicative (along V₀) (effLog s σ E)
local notation "Iⁿ" => fun n => multiplicative (V₀ n) (effLog s (ζ n) E)

theorem Family.process [IsFiniteMeasure Q] (C₀ : Balance N Q T ρ) :
    Process Q N T ρ (along V) (along V₀) 0 Iᵍ := by
  apply process_limit C₀ D₀.localLaw _ D₀.local_bound D₀.trace D₀.changes D₀.fee_eq D₀.fee_dom
  exact D₀.reached.mono fun _ hw => hw.mono fun _ h => h.1

def rawLike (N : Noise a P ℱ) (s : ℝ) (σ : Ω → ℝ) (X Y : Track Ω) (E : Fee Ω)
    (r : ℝ) (w : Ω) := exp (signedLog N s X Y E (min r (σ w)) w)

def sliceTimes (T c : ℝ) (σ : Ω → ℝ) (X : Track Ω) (n : ℕ) :=
  protect T (gapFloor c n) σ X

def likeSeq (N : Noise a P ℱ) (T s c : ℝ) (σ : Ω → ℝ) (X Y : Track Ω) (E : Fee Ω)
    (n : ℕ) := exponential (logCurrent N T s (sliceTimes T c σ X n) X Y E)

def priorSeq (N : Noise a P ℱ) (T s c : ℝ) (σ : Ω → ℝ) (X X₀ Y Y₀ : Track Ω) (E : Fee Ω)
    (n : ℕ) := exponential (logPrior N T s (sliceTimes T c σ X n) X X₀ Y Y₀ E)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Family.process

