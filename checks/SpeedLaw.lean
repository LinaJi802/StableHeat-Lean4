import checks.UnitPulse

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

variable {R R' : Ω × ℝ → ℝ} {Φ Ψ : Ω → ℝ}

def Speed (Q : Measure Ω) (ℱ : Filtration ℝ m) (T : ℝ)
    (X : Track Ω) (R : Ω × ℝ → ℝ) :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[ℱ s] A →
    Dynkin.Increment (Q.restrict A) s t R
      ((∫ w in A, X t w ∂Q) - ∫ w in A, X s w ∂Q)

namespace Speed
variable [IsFiniteMeasure Q]

omit [IsFiniteMeasure Q] in
lemma int (h : Speed Q ℱ T X R) (ht : 0 ≤ T) : Integrable R (clock Q 0 T) := by
  simpa only [Measure.restrict_univ] using
    (h 0 T le_rfl ht le_rfl _ MeasurableSet.univ).int

lemma same (h : Speed Q ℱ T X R) (he : R =ᵐ[clock Q 0 T] R') :
    Speed Q ℱ T X R' :=
  fun _ _ hs hst ht A hA =>
    (h _ _ hs hst ht A hA).congr (ae_mono (clock_le Q hs ht A) he) rfl

lemma mean (h : Speed Q ℱ T X R) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T)
    (hx : Trace Q ℱ T X X₀) :
    Mean Q ℱ a T X (allocate R) :=
  Mean.of_rates hx (allocate_int ha (h.int ht)) (EventuallyEq.of_eq (pace_allocate ha R)) h

end Speed

lemma roll_nonneg (hm : Measurable D) (hn : ∀ q, 0 ≤ D q)
    (hi : ∀ᵐ q ∂clock Q s t, Integrable (panel D q) (marks a))
    (hp : Integrable (pace a D) (clock Q s t)) : Integrable D (roll Q a s t) := by
  have hme : Measurable (Function.uncurry (panel D)) :=
    hm.comp MeasurableEquiv.prodAssoc.measurable
  rw [← roll_fubini,integrable_prod_iff hme.aestronglyMeasurable]
  refine ⟨hi,?_⟩
  simpa only [Function.uncurry,panel,Real.norm_of_nonneg (hn _)] using
    (show Integrable (fun q : Ω × ℝ => ∫ y, D (q.1,q.2,y) ∂marks a)
      (clock Q s t) from hp)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Speed.int
#print axioms StableHeat.Growth.Sampling.Quadratic.Speed.same
#print axioms StableHeat.Growth.Sampling.Quadratic.Speed.mean
#print axioms StableHeat.Growth.Sampling.Quadratic.roll_nonneg

