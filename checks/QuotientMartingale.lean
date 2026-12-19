import checks.RatioUnderDenominator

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


open Joint

variable {Q' : Measure Ω}

theorem quotient_martingale [IsFiniteMeasure Q] [IsFiniteMeasure Q']
    (ly : PastLaw Q Q' ℱ T (high Y)) (hy : Trace Q ℱ T Y Y₀)
    (hx : Process Q N T ρ X X₀ 0 J)
    (hp : ∀ s ∈ Icc (0:ℝ) T, ∀ w, 0 < Y s w)
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Martingale (fun i : Icc (0:ℝ) T => X i.val / Y i.val) (Horizon.during ℱ T) (c • Q') := by
  have hi (i : Icc (0:ℝ) T) : Integrable (X i.val / Y i.val) (c • Q') := by
    have h := (ratio_integral_event ly hy hx.trace i.property
      (hp _ i.property) MeasurableSet.univ).1
    exact (integrableOn_univ.mp h).smul_measure hc
  have hm (i : Icc (0:ℝ) T) : Measurable[ℱ i.val] (X i.val / Y i.val) :=
    (hx.trace.read _ i.property).div (hy.read _ i.property)
  let : IsFiniteMeasure (c • Q') := by
    constructor
    rw [smul_apply,smul_eq_mul]
    exact (ENNReal.mul_ne_top hc (measure_ne_top _ _)).lt_top
  refine ⟨fun i => (hm i).stronglyMeasurable,?_⟩
  intro i j hij
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le _)
    (hi j) (fun _ _ _ => (hi i).integrableOn) ?_ (hm i).aestronglyMeasurable).symm
  intro A ha _
  have h₁ := (ratio_integral_event ly hy hx.trace i.property (hp _ i.property) ha).2
  have h₂ := (ratio_integral_event ly hy hx.trace j.property (hp _ j.property) (ℱ.mono hij _ ha)).2
  rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,h₁,h₂,
    hx.setIntegral i.property j.property hij ha]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.quotient_martingale

