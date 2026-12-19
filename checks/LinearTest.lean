import checks.SignedTests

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

def currentEval (X : Path Ω) (f : Surface) (s : ℝ) (w : Ω) := SPDE.eval (X s w) (f s)

lemma StoppedLaw.linear [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (H : StoppedLaw Q N T ρ τ (currentExp X f) (previousExp X f)
      (priorCost a X f d ξ) (expJump a X f ξ))
    (C₀ : Balance N Q T ρ) (hB : 0 < B) (hb : FloorBefore Q τ (currentExp X f) B) :
    StoppedLaw Q N T ρ τ (currentEval X f) (previousEval X f)
      (linOffset a X f d ξ) (shock a f ξ) := by
  have he := (H.logarithm C₀ hB hb).neg C₀
  have hp (q : Ω × Mark) : 0 < pastValue (previousExp X f) q := exp_pos _
  convert he using 1
  · ext; simp [act,currentExp,currentEval,transform]
  · ext; simp [act,previousExp,previousEval,transform]
  · funext q
    rw [Pi.neg_apply,ruleOffset,priorCost]
    have hn := (hp q).ne'
    field_simp
  · funext q
    let v := pastValue (previousExp X f) q
    let k := shock a f ξ q
    change k = -(log (v + v * (exp (-k) - 1)) - log v)
    rw [show v + v * (exp (-k) - 1) = v * exp (-k) by ring,
      Real.log_mul (hp q).ne' (exp_pos _).ne',Real.log_exp]
    ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.linear

