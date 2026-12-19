import checks.LogExpansion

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

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)
variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
variable (R : Ceiling Q N T s σ X Y E B) (hc : 0 < c) (hi : ∀ᵐ w ∂Q, c ≤ X 0 w)
include M R hc hi
local notation "Hʳ" => localTilt Q N T s σ X Y E
local notation "β₁" => gainFactor s σ E
local notation "ρ₁" => gainFactor s σ E * ρ

theorem GapModel.log_limits (ha : a ∈ Ioo (1:ℝ) 2)
    (hj : Integrable (bracket ρ₁ (effLog s σ E)) (roll Hʳ a 0 T))
    (hk : Integrable (bracket ρ₁ (onBand s σ (realLog ρ))) (roll Hʳ a 0 T)) :
    LogLimits Hʳ N T s σ ρ ρ₁ E
      (residualAt a (signedLog N s X Y E) (likeDrift ρ ρ₁ s E) σ)
      (residualAt a (logPart s X) (after s (logBill ρ ρ₁)) σ) := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have h₁ := M.like_terminal R hc hi hj
  have h₂ := M.gap_terminal R hc hi hk
  have hf : ∀ q, (ρ₁) q ≠ ∞ := fun q => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M.finite q)
  have hm : MarkReal ℱ (onBand s σ (realLog ρ)) :=
    R.cut.mark (after_mark ((mark_rate M.balance.meas).unary Real.measurable_log) s)
  refine ⟨h₁,h₂,(h₁.square_boxes S.tilted ha hf (R.cut.mark (like_mark M.mark s))).2,
    (h₂.square_boxes S.tilted ha hf hm).2,sliceTimes T c σ X,
    S.history.ac.ae_le (M.exhaust R.cut c),?_⟩
  intro k
  have h := M.shield R.cut hc hi k
  have hl : ∀ w, sliceTimes T c σ X k w ≤ σ w := fun _ => min_le_left _ _
  have hu : roll Hʳ a 0 T ≪ roll Q a 0 T := S.history.ac.prod Measure.AbsolutelyContinuous.rfl
  have hg : ∀ᵐ q ∂roll Hʳ a 0 T, multiplicativeGap X₀ J ρ q :=
    hu.ae_le (M.rule.mono fun _ h => ⟨Update.pos h,Update.first h⟩)
  have hx := S.process M.gap
    (revised_test measurable_const M.balance.meas (MarkReal.const ℱ 0) M.gap.points.mark)
  rw [revise_twice] at hx
  refine ⟨h.cut,hl,?_⟩
  intro D hd
  have hi' : Integrable D (roll Hʳ a 0 T) := by
    rcases hd with rfl|hd
    · exact S.combined_like M h (R.reduce h.cut hl)
    rw [mem_singleton_iff] at hd
    rw [hd]
    exact (h.ac S.history.ac).combined hg M.balance.meas S.tilted hx R.beginAt
      (shorten_energy h.cut hl hk)
  exact ⟨hi',drift_boxes hi'⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.log_limits

