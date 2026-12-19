import checks.ExponentialCosts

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


def oneFee (ρ : Ω × Mark → ℝ≥0∞) (L₀ : Track Ω) (I D J : Fee Ω) (q : Ω × Mark) :=
  pastValue L₀ q * D q + (ρ q).toReal * (I q - pastValue L₀ q * J q)

theorem unary_rule [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ D J)
    (hy : Trace Q ℱ T Y Y₀) (hj : Changes Q N T Y Y₀ I) (hl : Trace Q ℱ T L L₀)
    (hc : ∀ᵐ w ∂Q, ∀ l r, (0:ℝ) ≤ l → l ≤ r → r ≤ T →
      |move Y w l r - linear L X w l r| ≤ C*(move X w l r)^2 ∧
      (move Y w l r)^2 ≤ B*(move X w l r)^2) :
    Process Q N T ρ Y Y₀ (oneFee ρ L₀ I D J) I := by
  have h₁ : Dominates Q 0 T C (err X (flat 0) Y L (flat 0)) (twoSquares X (flat 0)) := by
    filter_upwards [hc] with w hw l r hl h hr
    simpa [err,twoSquares,sqEdge,move,linear,flat] using (hw l r hl h hr).1
  have h₂ : Dominates Q 0 T B (sqEdge Y) (twoSquares X (flat 0)) := by
    filter_upwards [hc] with w hw l r hl h hr
    simpa [twoSquares,sqEdge,move,flat] using (hw l r hl h hr).2
  apply (chain_rule C₀ hx (constant Q N T ρ 0) hy hj hl (trace_flat Q ℱ T 0) h₁ h₂).drift
  exact ae_of_all _ fun q => by simp [oneFee,derived,impulse,diffMark]

def exponential (X : Track Ω) (s : ℝ) (w : Ω) := exp (X s w)

def multiplicative (L₀ : Track Ω) (I : Fee Ω) (q : Ω × Mark) :=
  pastValue L₀ q * (exp (I q)-1)

lemma Trace.exponential (hx : Trace Q ℱ T X X₀) :
    Trace Q ℱ T (Quadratic.exponential X) (Quadratic.exponential X₀) :=
  hx.pair hx (f := fun x _ => exp x) continuous_fst.rexp

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.unary_rule
#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.exponential

