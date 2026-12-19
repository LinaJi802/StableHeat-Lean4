import checks.RelativeError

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

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)

variable (S : Shield Q ℱ T τ X X₀ δ)
include M S

local notation "Xᶜ" => held T τ X
local notation "Yᶜ" => held T τ Y
local notation "Xᵖ" => heldAt T τ X X₀
local notation "Yᵖ" => heldAt T τ Y Y₀
local notation "Uᶜ" => ratioLog Xᶜ Yᶜ
local notation "Uᵖ" => ratioLog Xᵖ Yᵖ

lemma GapModel.ratio_control :
    Dominates Q 0 T (errCap δ) (err Xᶜ Yᶜ Uᶜ (slope δ 1 Xᶜ) (slope δ (-1) Yᶜ))
      (twoSquares Xᶜ Yᶜ) ∧
    Dominates Q 0 T (sqCap δ) (sqEdge Uᶜ) (twoSquares Xᶜ Yᶜ) := by
  have hh : ∀ᵐ w ∂Q, ∀ l r, (0:ℝ) ≤ l → l ≤ r → r ≤ T →
      |err Xᶜ Yᶜ Uᶜ (slope δ 1 Xᶜ) (slope δ (-1) Yᶜ) w l r| ≤
        errCap δ * twoSquares Xᶜ Yᶜ w l r ∧
      |sqEdge Uᶜ w l r| ≤ sqCap δ * twoSquares Xᶜ Yᶜ w l r := by
    filter_upwards [held_eq S.cut M.gap.trace,held_eq S.cut M.low.trace,S.lower,M.bound,
      M.clamped_log S] with w hx hy hh hb hu l r hl hlr hr
    simp only [err,linear,sqEdge,twoSquares,move,slope,ratioLog,hx,hy,abs_sq]
    rcases le_or_gt (τ w) l with he|he
    · simp [min_eq_right he,min_eq_right (he.trans hlr)]
    rw [min_eq_left he.le]
    obtain ⟨ε,hε,hc⟩ := hb
    have hv : min r (τ w) ∈ Icc (0:ℝ) (τ w) :=
      ⟨le_min (hl.trans hlr) (S.cut.range w).1,min_le_right _ _⟩
    obtain ⟨h₁,h₂,h₃⟩ := hc l ⟨hl,hlr.trans hr⟩
    obtain ⟨h₄,h₅,h₆⟩ := hc _ ⟨hv.1,(min_le_left _ _).trans hr⟩
    have hg := hh l ⟨hl,he⟩
    rw [max_eq_right hg,max_eq_right (hg.trans h₂)]
    refine relative_error S.pos hg (hg.trans h₂) ?_ ?_ ?_ rfl
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
    · change |ratioLog X Y (min r (τ w)) w - ratioLog X Y l w| ≤ _
      exact (abs_sub _ _).trans ((add_le_add (hu _ hv) (hu _ ⟨hl,he.le⟩)).trans_eq (two_mul _).symm)
  exact ⟨hh.mono fun _ h l r hl hlr hr => (h l r hl hlr hr).1,
    hh.mono fun _ h l r hl hlr hr => (h l r hl hlr hr).2⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_control

