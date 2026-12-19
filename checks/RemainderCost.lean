import checks.SignedWeights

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

def err (X Y U L M : Track Ω) (w : Ω) (l r : ℝ) :=
  move U w l r - linear L X w l r - linear M Y w l r

def twoSquares (X Y : Track Ω) (w : Ω) (l r : ℝ) :=
  sqEdge X w l r + sqEdge Y w l r

def diffMark (L₀ M₀ : Track Ω) (I J K : Fee Ω) (q : Ω × Mark) :=
  I q - pastValue L₀ q * J q - pastValue M₀ q * K q

def derived (ρ : Ω × Mark → ℝ≥0∞) (L₀ M₀ : Track Ω) (I D J E K : Fee Ω)
    (q : Ω × Mark) :=
  pastValue L₀ q * D q + pastValue M₀ q * E q +
    impulse ρ (diffMark L₀ M₀ I J K) q

lemma Dominates.restrict (hd : Dominates Q 0 T C F F') (hs : 0 ≤ s) (ht : t ≤ T) :
    Dominates Q s t C F F' := by
  filter_upwards [hd] with w hw l r hl hlr hr
  exact hw l r (hs.trans hl) hlr (hr.trans ht)

theorem cost_identity [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ D J)
    (hy : Process Q N T ρ Y Y₀ E K) (hu : Trace Q ℱ T U U₀) (hj : Changes Q N T U U₀ I)
    (hl : Trace Q ℱ T L L₀) (hm : Trace Q ℱ T M M₀)
    (hc : Dominates Q 0 T C (err X Y U L M) (twoSquares X Y))
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hw : Weight ℱ Q s W)
    (hn : ∀ᵐ w ∂Q, 0 ≤ W w) :
    Integrable (impulse ρ (diffMark L₀ M₀ I J K)) (roll Q a s t) ∧
    bill Q a s t W (impulse ρ (diffMark L₀ M₀ I J K)) =
      value Q s t W U - bill Q a s t W (fun q => pastValue L₀ q * D q) -
        bill Q a s t W (fun q => pastValue M₀ q * E q) := by
  have h₀ := endpoints hu hj hs hst ht hw
  have h₁ := linear_claim hx.trace hx.points hx.mean hl hs hst ht hw
  have h₂ := linear_claim hy.trace hy.points hy.mean hm hs hst ht hw
  have h₃ := (hx.quadratic hs hst ht hw).add (hy.quadratic hs hst ht hw)
  exact ((h₀.sub h₁).sub h₂).squeeze h₃ C₀ hs hst ht hw hn (hc.restrict hs ht)
    (by rw [impulse_add];exact (hx.cost hs ht).add (hy.cost hs ht))
    (by rw [impulse_add];exact bill_add hw (hx.cost hs ht) (hy.cost hs ht))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.cost_identity

