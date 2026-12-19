import checks.LinearRates

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {Ω : Type*} {m : MeasurableSpace Ω}

def testNow (a t x : ℝ) (X Y : Path Ω) (φ : ℝ → ℝ) :=
  currentEval X (slide a t x φ) - currentEval Y (slide a t x φ)

def testPrior (a t x : ℝ) (X Y : Path Ω) (φ : ℝ → ℝ) :=
  previousEval X (slide a t x φ) - previousEval Y (slide a t x φ)

def testCost (a t x : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω) (φ : ℝ → ℝ) :=
  linOffset a X (slide a t x φ) (slideOp a t x φ) ξ -
  linOffset a Y (slide a t x φ) (slideOp a t x φ) ξ'

def testMark (a t x : ℝ) (ξ ξ' : Density Ω) (φ : ℝ → ℝ) :=
  shock a (slide a t x φ) ξ - shock a (slide a t x φ) ξ'

def piNow (a t x : ℝ) (X Y : Path Ω) (φ : ℝ → ℝ) :=
  testNow a t x X Y (carrier a φ) / testNow a t x X Y (StableHeat.F a)

def piPrior (a t x : ℝ) (X Y : Path Ω) (φ : ℝ → ℝ) :=
  testPrior a t x X Y (carrier a φ) / testPrior a t x X Y (StableHeat.F a)

def piCost (a t x : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω) (φ : ℝ → ℝ) :=
  ratioOffset (testPrior a t x X Y (carrier a φ)) (testPrior a t x X Y (StableHeat.F a))
    (testCost a t x X Y ξ ξ' (carrier a φ)) (testCost a t x X Y ξ ξ' (StableHeat.F a))

def piMark (a t x : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω) (φ : ℝ → ℝ) :=
  ratioMark (testPrior a t x X Y (carrier a φ)) (testPrior a t x X Y (StableHeat.F a))
    (testMark a t x ξ ξ' (carrier a φ)) (testMark a t x ξ ξ' (StableHeat.F a))

def piFee (ρ : Ω × Mark → ℝ≥0∞) (a t x : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω)
    (φ : ℝ → ℝ) := charge ρ (piCost a t x X Y ξ ξ' φ) (piMark a t x X Y ξ ξ' φ)

def logFee (ρ : Ω × Mark → ℝ≥0∞) (a t x : ℝ) (X Y : Path Ω) (ξ ξ' : Density Ω)
    (φ : ℝ → ℝ) :=
  charge ρ (ruleOffset (fun y => 1/y) (piPrior a t x X Y φ) (piCost a t x X Y ξ ξ' φ))
    (diffStep log (piPrior a t x X Y φ) (piMark a t x X Y ξ ξ' φ))

variable {a t x r C : ℝ} {b : ℝ × ℝ} {X Y : Path Ω} {w : Ω}
lemma pi_value_at (X Y : Path Ω) (a h : ℝ) (b : ℝ × ℝ) (φ : ℝ → ℝ) (w : Ω) (v : ℝ) :
    piNow a (b.1+h) b.2 X Y φ (age h b.1 v) w = piValue X Y a h φ (b,w) v := rfl

lemma pi_log_at (X Y : Path Ω) (a h C : ℝ) (b : ℝ × ℝ) (w : Ω) (v : ℝ) :
    act log (piNow a (b.1+h) b.2 X Y (spatial a C)) (age h b.1 v) w =
      lValue X Y a h C (b,w) v := rfl

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.pi_value_at
#print axioms StableHeat.Growth.Sampling.Quadratic.pi_log_at

