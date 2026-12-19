import checks.ClockedBudget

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

variable {w : Ω} {h : ℝ} {f g : ℝ → ℝ}

lemma bracket_mark (hm : MarkTest ℱ ρ) (hj : MarkReal ℱ J) : MarkReal ℱ (bracket ρ J) :=
  (mark_rate hm).mul (hj.unary (f := fun x => x ^ 2) (measurable_id'.pow_const 2))

omit m in
lemma bracket_band (ρ : Ω × Mark → ℝ≥0∞) (s : ℝ) (τ : Ω → ℝ) (J : Fee Ω) :
    bracket ρ (onBand s τ J) = onBand s τ (bracket ρ J) := by
  funext q
  by_cases h : s < q.2.1 <;> by_cases h' : q.2.1 ≤ τ q.1 <;>
    simp [bracket,onBand,impulse,paidUntil,after,h,h']

omit m in
lemma bracket_after (ρ : Ω × Mark → ℝ≥0∞) (s : ℝ) (J : Fee Ω) :
    bracket ρ (after s J) = after s (bracket ρ J) := by
  funext q
  by_cases h : s < q.2.1 <;> simp [bracket,impulse,after,h]

theorem band_energy [IsFiniteMeasure Q]
    (hh : 0 < h) (hu : 0 ≤ u) (hc : Cutoff ℱ t τ) (hm : MarkTest ℱ ρ) (hj : MarkReal ℱ J)
    (hb : ∀ᵐ w ∂Q, ∃ v f, τ w = age h t v ∧ FeeOn w a h t u v (bracket ρ J) f ∧
      (∫ s in Ioc u v, f s) ≤ B) :
    Integrable (bracket ρ (onBand (age h t u) τ J)) (roll Q a 0 t) := by
  rw [bracket_band]
  let D := onBand (age h t u) τ (bracket ρ J)
  have hD : Measurable D := (hc.mark (after_mark (bracket_mark hm hj) _)).meas
  have hn : ∀ q, 0 ≤ bracket ρ J q := fun _ =>
    mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hv : ∀ᵐ w ∂Q, Integrable (fun p => D (w,p)) (ticks a 0 t) ∧
      (∫ p, ‖D (w,p)‖ ∂ticks a 0 t) ≤ B := by
    filter_upwards [hb] with w hw
    obtain ⟨v,f,h₁,h₂,h₃⟩ := hw
    have hr := h₂.receipt hh hc.time hu h₁ hc hD hn
    refine ⟨hr.1,?_⟩
    simp only [D,Real.norm_of_nonneg (band_nn _ _ hn _)]
    exact hr.2.trans_le h₃
  rw [roll,integrable_prod_iff hD.aestronglyMeasurable]
  refine ⟨hv.mono fun _ hw => hw.1,(integrable_const B).mono'
    hD.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
  filter_upwards [hv] with w hw
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  exact hw.2

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bracket_mark
#print axioms StableHeat.Growth.Sampling.Quadratic.bracket_band
#print axioms StableHeat.Growth.Sampling.Quadratic.bracket_after
#print axioms StableHeat.Growth.Sampling.Quadratic.band_energy

