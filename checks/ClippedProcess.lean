import checks.LogClipError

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


variable {ρ' : Ω × Mark → ℝ≥0∞}

variable {ε : ℝ} {Q' : Measure Ω}

def act (f : ℝ → ℝ) (X : Track Ω) (r : ℝ) (w : Ω) := f (X r w)

def stepAt (ε : ℝ) (X₀ : Track Ω) (J : Fee Ω) (q : Ω × Mark) :=
  logStep ε (pastValue X₀ q) (J q)

def stepBill (ρ : Ω × Mark → ℝ≥0∞) (ε : ℝ) (X₀ : Track Ω) (J : Fee Ω) (q : Ω × Mark) :=
  (ρ q).toReal * stepAt ε X₀ J q - floorSlope ε (pastValue X₀ q) * J q

lemma Trace.act {f : ℝ → ℝ} (h : Trace Q ℱ T X X₀) (hf : Continuous f) :
    Trace Q ℱ T (Quadratic.act f X) (Quadratic.act f X₀) :=
  h.pair h (f := fun x _ => f x) (hf.comp continuous_fst)

lemma stepBill_mark (hm : MarkTest ℱ ρ) (he : 0 < ε)
    (hx : Earlier ℱ X₀) (hj : MarkReal ℱ J) : MarkReal ℱ (stepBill ρ ε X₀ J) :=
  ((mark_rate hm).mul (((hx.mark.add hj).unary (floorLog_cont he).measurable).sub
    (hx.mark.unary (floorLog_cont he).measurable))).sub
      ((hx.mark.unary (floorSlope_cont he).measurable).mul hj)

lemma Process.clipped [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ (revised 1 ρ 0 J) J)
    (he : 0 < ε)
    (hl : ∀ᵐ w ∂Q, ∀ l r, (0:ℝ) ≤ l → l ≤ r → r ≤ T →
      2*ε ≤ X l w ∨ X r w = X l w) :
    Process Q N T ρ (act (floorLog ε) X) (act (floorLog ε) X₀)
      (stepBill ρ ε X₀ J) (stepAt ε X₀ J) := by
  have hy := hx.trace.act (floorLog_cont he)
  have hj : Changes Q N T (act (floorLog ε) X) (act (floorLog ε) X₀) (stepAt ε X₀ J) :=
    hx.points.pair hx.points hx.trace.past hx.trace.past
      (f := fun x _ => floorLog ε x) ((floorLog_cont he).comp continuous_fst).measurable
  have hs := hx.trace.act (floorSlope_cont he)
  apply (unary_rule C₀ hx hy hj hs (C := 3/ε^2) (B := (2/ε)^2) ?_).drift
  · filter_upwards with q
    simp only [oneFee,act,pastValue,revised,Pi.zero_apply,Pi.one_apply,ENNReal.toReal_one,stepBill]
    ring
  filter_upwards [hl] with w hw l r hl h hr
  rcases hw l r hl h hr with hv|hv
  · exact floor_taylor he hv (X r w)
  simp [act,linear,move,hv]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.act
#print axioms StableHeat.Growth.Sampling.Quadratic.stepBill_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.Process.clipped

