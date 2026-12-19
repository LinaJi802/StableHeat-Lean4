import checks.RateTrace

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

lemma Mean.of_primitive [IsFiniteMeasure Q]
    (hx : Trace Q ℱ T X X₀) (hi : Integrable D (roll Q a 0 T))
    (hp : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ᵐ w ∂Q,
      (∫ x in Ioc s t, pace a D (w,x)) = X t w - X s w) :
    Mean Q ℱ a T X D := by
  refine Mean.of_rates hx hi EventuallyEq.rfl ?_
  intro s t hs hst ht A hA
  have hh := (pace_fubini hi).2.1.mono_measure (clock_le Q hs ht A)
  refine ⟨hh,?_⟩
  rw [clock,integral_prod _ hh,← integral_sub
    (hx.weight ⟨hs.trans hst,ht⟩).int.integrableOn (hx.weight ⟨hs,hst.trans ht⟩).int.integrableOn]
  exact integral_congr_ae (ae_restrict_of_ae (hp s t hs hst ht))

/-- A bounded absolutely continuous compensator has zero quadratic variation. -/
theorem built_process [IsFiniteMeasure Q] (N : Noise a P ℱ) (ρ : Ω × Mark → ℝ≥0∞)
    (hT : 0 ≤ T) (hd : MarkReal ℱ D) (hi : Integrable D (roll Q a 0 T))
    (hb : ∃ C : ℝ, ∀ᵐ w ∂Q, (∫ s in Ioc (0:ℝ) T, |pace a D (w,s)|) ≤ C) :
    Process Q N T ρ (built (pace a D)) (built (pace a D)) D 0 := by
  have hr := (pace_fubini hi).2.1
  have hx := trace_built hT (earlier_pace hd a) hr hb
  refine ⟨hx,⟨measurable_const,ae_of_all _ fun w p _ _ => sub_self _⟩,
    Mean.of_primitive hx hi ?_,?_,Mean.of_primitive hx.square ?_ ?_⟩
  · intro s t hs hst ht
    filter_upwards [hr.prod_right_ae] with w hw
    exact (primitive_sub (f := fun x => pace a D (w,x)) hs hst ht hw).symm
  · rw [show bracket ρ 0 = 0 from funext fun q => by simp [bracket,impulse]]
    exact integrable_zero _ _ _
  · convert (hx.carry le_rfl le_rfl hi).const_mul 2 using 1
    funext q
    simp [secondBill,bracket,impulse]
  intro s t hs hst ht
  rw [pace_zero_jump]
  filter_upwards [hr.prod_right_ae] with w hw
  exact square_primitive (f := fun x => pace a D (w,x)) hs hst ht hw

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.of_primitive
#print axioms StableHeat.Growth.Sampling.Quadratic.built_process

