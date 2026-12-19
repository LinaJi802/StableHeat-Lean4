import checks.TiltedTransit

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

variable {σ τ : Ω → ℝ}
open Joint

variable {R R' : Ω × ℝ → ℝ}

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

variable {D' E' I' K' : Fee Ω}
  [IsProbabilityMeasure P] [IsFiniteMeasure Q]
  (hx : StoppedLaw Q N T ρ τ X X₀ D J)
  (hy : StoppedLaw Q N T ρ τ Y Y₀ E K)
  (C₀ : Balance N Q T ρ)

include C₀ hx in
lemma StoppedLaw.neg : StoppedLaw Q N T ρ τ (-X) (-X₀) (-D) (-J) := by
  have h := hx.affine hx C₀ (-1) 0
  convert h using 1 <;> ext <;> simp [mix,mixFee]

include C₀ hx hy in
lemma StoppedLaw.sub : StoppedLaw Q N T ρ τ (X-Y) (X₀-Y₀) (D-E) (J-K) := by
  have h := hx.affine hy C₀ 1 (-1)
  convert h using 1 <;> ext <;> simp [mix,mixFee,sub_eq_add_neg]

include C₀ hx hy in
lemma StoppedLaw.add : StoppedLaw Q N T ρ τ (X+Y) (X₀+Y₀) (D+E) (J+K) := by
  have h := hx.affine hy C₀ 1 1
  convert h using 1 <;> ext <;> simp [mix,mixFee]

def ratioOffset (X₀ Y₀ : Track Ω) (D E : Fee Ω) (q : Ω × Mark) :=
  D q / pastValue Y₀ q - pastValue X₀ q * E q / pastValue Y₀ q ^ 2

def ratioMark (X₀ Y₀ : Track Ω) (J K : Fee Ω) (q : Ω × Mark) :=
  (pastValue X₀ q + J q) / (pastValue Y₀ q + K q) - pastValue X₀ q / pastValue Y₀ q

include C₀ hx hy in
lemma StoppedLaw.quotient {δ : ℝ} (hd : 0 < δ) (hl : FloorBefore Q τ Y δ) :
    StoppedLaw Q N T ρ τ (X / Y) (X₀ / Y₀) (ratioOffset X₀ Y₀ D E) (ratioMark X₀ Y₀ J K) := by
  have h := hx.mul (hy.inverse C₀ hd hl) C₀
  convert h using 1
  · ext; simp [timesTrack,act,div_eq_mul_inv]
  · ext; simp [timesTrack,act,div_eq_mul_inv]
  · funext q
    simp only [ratioOffset,prodOffset,ruleOffset,pastValue,act,invSlope]
    ring
  · funext q
    simp only [ratioMark,productMark,pastValue,act,diffStep]
    ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.neg
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.sub
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.add
#print axioms StableHeat.Growth.Sampling.Quadratic.StoppedLaw.quotient

