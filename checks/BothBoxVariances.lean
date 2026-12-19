import checks.IsometryViaBoxes
import checks.PairOfLogLimits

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

theorem GapModel.box_variances {U V : Ω → ℝ} (ha : a ∈ Ioo (1:ℝ) 2)
    (h : LogLimits Hʳ N T s σ ρ ρ₁ E U V) :
    IsometryAt Hʳ U (fun w => built (pace a (bracket ρ₁ (likeJump s E))) (σ w) w) ∧
    IsometryAt Hʳ V (fun w => built (pace a (bracket ρ₁ (after s (realLog ρ)))) (σ w) w) := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have hf : ∀ q, (ρ₁) q ≠ ∞ := fun q => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (M.finite q)
  have hm : MarkReal ℱ (onBand s σ (realLog ρ)) :=
    R.cut.mark (after_mark ((mark_rate M.balance.meas).unary Real.measurable_log) s)
  have h₁ := isometry_via_boxes S.tilted ha hf (R.cut.mark (like_mark M.mark s)) h.first h.mart_r
  have h₂ := isometry_via_boxes S.tilted ha hf hm h.second h.mart_g
  rw [cut_bracket,show debit a T (paidUntil σ (bracket ρ₁ (likeJump s E))) = _
    from funext (debit_cut R.cut a (bracket ρ₁ (likeJump s E)))] at h₁
  rw [onBand,cut_bracket,show debit a T (paidUntil σ (bracket ρ₁ (after s (realLog ρ)))) = _
    from funext (debit_cut R.cut a (bracket ρ₁ (after s (realLog ρ))))] at h₂
  exact ⟨h₁,h₂⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.box_variances

