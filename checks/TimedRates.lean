import checks.WindowReduction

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

variable {k : ℝ} {Z Z' : Ω → ℝ → ℝ}


/-- Time integral on a predictable interval, carried flat after the stop. -/
def withinSpan (s : ℝ) (τ : Ω → ℝ) (R : Ω × ℝ → ℝ) (q : Ω × ℝ) :=
  if s < q.2 ∧ q.2 ≤ τ q.1 then R q else 0

def Timed (ℱ : Filtration ℝ m) (R : Ω × ℝ → ℝ) :=
  Measurable[pred ℱ] (fun q : ℝ × Ω => R (q.2,q.1))

lemma Timed.meas (h : Timed ℱ R) : Measurable R :=
  (Measurable.mono (show Measurable[pred ℱ] _ from h) (pred_below ℱ) le_rfl).comp
    measurable_swap

lemma Timed.restrict (h : Timed ℱ R) (hc : Cutoff ℱ T τ) (s) :
    Timed ℱ (withinSpan s τ R) := by
  let _ := pred ℱ
  exact Measurable.ite (((past_time ℱ) measurableSet_Ioi).inter hc.predictable) h measurable_const

lemma Timed.bank (h : Timed ℱ R) : Earlier ℱ (built R) := earlier_built h

lemma Timed.int [IsFiniteMeasure Q] (h : Timed ℱ R)
    (hi : ∀ᵐ w ∂Q, IntegrableOn (fun r => R (w,r)) (Ioc (0:ℝ) T) ∧
      (∫ r in Ioc (0:ℝ) T, |R (w,r)|) ≤ B) : Integrable R (clock Q 0 T) := by
  have hm := h.meas.aestronglyMeasurable (μ := clock Q 0 T)
  refine (integrable_prod_iff hm).mpr ⟨hi.mono fun _ h => h.1,
    (integrable_const B).mono' hm.norm.integral_prod_right' ?_⟩
  filter_upwards [hi] with w hw
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Real.norm_eq_abs] using hw.2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Timed.restrict
#print axioms StableHeat.Growth.Sampling.Quadratic.Timed.int

