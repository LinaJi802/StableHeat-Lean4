import checks.UnaryRule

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


lemma multiplicative_mark (hl : Earlier ℱ L₀) (hj : MarkReal ℱ I) :
    MarkReal ℱ (multiplicative L₀ I) :=
  hl.mark.mul (hj.unary (f := fun z => exp z - 1) (by fun_prop))

lemma Changes.exp (hj : Changes Q N T X X₀ J) (hx : Trace Q ℱ T X X₀) :
    Changes Q N T (exponential X) (exponential X₀) (multiplicative (exponential X₀) J) := by
  refine ⟨multiplicative_mark hx.exponential.past hj.mark,?_⟩
  filter_upwards [hj.jumps] with w hw p hp hn
  unfold exponential multiplicative pastValue
  rw [← hw _ hp hn,Real.exp_sub,mul_sub,mul_div_cancel₀ _ (exp_pos _).ne',mul_one]

theorem exponential_rule [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ (compRate ρ J) J) :
    Process Q N T ρ (exponential X) (exponential X₀) 0 (multiplicative (exponential X₀) J) := by
  obtain ⟨A,hA⟩ := hx.trace.bound
  have hh : ∀ᵐ w ∂Q, ∀ l r, (0:ℝ) ≤ l → l ≤ r → r ≤ T →
      |move (exponential X) w l r - linear (exponential X) X w l r| ≤ exp A*(move X w l r)^2 ∧
      (move (exponential X) w l r)^2 ≤ (exp A)^2*(move X w l r)^2 := by
    filter_upwards [hA] with w hw l r hl hlr hr
    exact exp_bounds ((le_abs_self _).trans (hw _ ⟨hl,hlr.trans hr⟩))
      ((le_abs_self _).trans (hw _ ⟨hl.trans hlr,hr⟩))
  apply (unary_rule C₀ hx hx.trace.exponential (hx.points.exp hx.trace) hx.trace.exponential hh).drift
  refine ae_of_all _ fun q => ?_
  simp only [compRate,oneFee,multiplicative,Pi.zero_apply]
  ring

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Changes.exp
#print axioms StableHeat.Growth.Sampling.Quadratic.exponential_rule

