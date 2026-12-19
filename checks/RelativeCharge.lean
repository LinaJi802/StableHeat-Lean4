import checks.StreamTransit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

lemma quotient_exp_step (x y u v : ℝ) (hy : 0 < y) :
    (x+x*(exp (-u)-1))/(y+y*(exp (-v)-1))-x/y = x/y*(exp (-(u-v))-1) := by
  rw [show x+x*(exp (-u)-1) = x * exp (-u) by ring,
    show y+y*(exp (-v)-1) = y * exp (-v) by ring,
    show -(u-v) = -u - -v by ring,exp_sub]
  field_simp

lemma quotient_charge (x y A B u v p : ℝ) (hy : 0 < y) :
    -x*(A-u)/y - x*(-y*(B-v))/y^2 +
      p*((x+x*(exp (-u)-1))/(y+y*(exp (-v)-1))-x/y) =
    x/y*(-(A-B)) + x/y*(p*(exp (-(u-v))-1)+(u-v)) := by
  rw [quotient_exp_step x y u v hy]
  field_simp
  ring

variable {Ω : Type*}

def relativeNow (Y : Path Ω) (V W : Surface) := currentExp Y W / currentExp Y V
def relativePrior (Y : Path Ω) (V W : Surface) := previousExp Y W / previousExp Y V
def relativeCost (a : ℝ) (Y : Path Ω) (ξ' : Density Ω) (V W : Surface) :=
  ratioOffset (previousExp Y W) (previousExp Y V)
    (priorCost a Y W (react a W) ξ') (priorCost a Y V (react a V) ξ')
def relativeJump (a : ℝ) (Y : Path Ω) (ξ' : Density Ω) (V W : Surface) :=
  ratioMark (previousExp Y W) (previousExp Y V) (expJump a Y W ξ') (expJump a Y V ξ')
def relativeFee (ρ : Ω × Mark → ℝ≥0∞) (a : ℝ) (Y : Path Ω) (ξ' : Density Ω)
    (V W : Surface) :=
  charge ρ (relativeCost a Y ξ' V W) (relativeJump a Y ξ' V W)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.quotient_exp_step
#print axioms StableHeat.Growth.Sampling.Quadratic.quotient_charge

