import checks.StopProcess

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

lemma Weight.of_events [IsFiniteMeasure Q] (hw : Weight ℱ Q s W)
    (hi : Integrable Φ Q) (hj : Integrable Ψ Q)
    (he : ∀ A, MeasurableSet[ℱ s] A → (∫ w in A, Φ w ∂Q) = ∫ w in A, Ψ w ∂Q) :
    (∫ w, W w * Φ w ∂Q) = ∫ w, W w * Ψ w ∂Q := by
  have h : Q[Φ | ℱ s] =ᵐ[Q] Q[Ψ | ℱ s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hj
      (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp (ℱ.le s) hi hA,he A hA]
  change (∫ w, (W * Φ) w ∂Q) = ∫ w, (W * Ψ) w ∂Q
  rw [← integral_condExp (ℱ.le s),← integral_condExp (ℱ.le s) (f := W * Ψ)]
  apply integral_congr_ae
  exact (condExp_mul_of_stronglyMeasurable_left hw.past.stronglyMeasurable
    (hw.prod_int hi) hi).trans ((Filter.EventuallyEq.rfl.mul h).trans
      (condExp_mul_of_stronglyMeasurable_left hw.past.stronglyMeasurable
        (hw.prod_int hj) hj).symm)

lemma Weight.pair_bill [SFinite Q] (hw : Weight ℱ Q s W) (hi : Integrable D (roll Q a s t)) :
    bill Q a s t W D = ∫ w, W w * (∫ p, D (w,p) ∂ticks a s t) ∂Q := by
  rw [bill,roll,integral_prod _ (hw.lift hi)]
  simp_rw [integral_const_mul]

lemma Mean.of_events [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (hi : Integrable D (roll Q a 0 T))
    (he : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ A, MeasurableSet[ℱ s] A →
      (∫ w in A, move X w s t ∂Q) = ∫ q, D q ∂roll (Q.restrict A) a s t) :
    Mean Q ℱ a T X D := by
  refine ⟨hi,fun s t hs hst ht W hw => ?_⟩
  have hj := hi.mono_measure (roll_le Q a hs ht)
  rw [hw.pair_bill hj]
  apply hw.of_events (move_int hx hs hst ht) hj.integral_prod_left
  intro A hA
  have hh : Integrable D (roll (Q.restrict A) a s t) := by
    rw [roll,Measure.restrict_prod_eq_prod_univ]; exact hj.integrableOn
  rw [he s t hs hst ht A hA,roll,integral_prod _ hh]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Weight.of_events
#print axioms StableHeat.Growth.Sampling.Quadratic.Weight.pair_bill
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.of_events

