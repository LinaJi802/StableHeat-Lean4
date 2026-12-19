import checks.RevisedLog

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

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]

variable (R : Ceiling Q N T s τ X Y E B)
local notation "Zᶜ" => logCurrent N T s τ X Y E
local notation "Zᵖ" => logPrior N T s τ X X₀ Y Y₀ E
include R

omit [IsProbabilityMeasure P] [IsFiniteMeasure Q] in
lemma GapModel.corr_cap :
    ∀ᵐ w ∂Q, collected N (corrJump s E) (τ w) w ≤ B + 2 * |log δ| / 9 := by
  filter_upwards [R.cap,M.clamped_log S] with w hw hh
  have ht : τ w ∈ Icc (0:ℝ) (τ w) := ⟨(S.cut.range w).1,le_rfl⟩
  have h₁ := hw _ ht
  have h₂ := (abs_le.mp (hh _ ht)).2
  have h₃ := (abs_le.mp (hh _ ⟨le_min ht.1 R.beginAt.1,min_le_left (τ w) s⟩)).1
  unfold signedLog at h₁
  rw [min_comm (τ w) s] at h₁
  rw [min_comm (τ w) s] at h₃
  linarith only [h₁,h₂,h₃]

omit [IsProbabilityMeasure P] [IsFiniteMeasure Q] in
lemma GapModel.signature_path :
    ∀ᵐ w ∂Q, ∀ r, Zᶜ r w = signedLog N s X Y E (min r (τ w)) w := by
  filter_upwards [M.held_ratio S,held_eq (Cutoff.constant R.beginAt ℱ) (M.ratio_trace S)]
    with w hw hh r
  simp only [logCurrent,mix,hh,hw,collected_until,signedLog,
    show min (min r s) (τ w) = min (min r (τ w)) s by ac_rfl]
  ring

lemma GapModel.signature :
    Process Q N T ρ Zᶜ Zᵖ (compRate ρ (effLog s τ E)) (effLog s τ E) := by
  have hx := M.ratio_process S
  have hy := hx.stopped (Cutoff.constant R.beginAt ℱ)
  have hz := counted_cut M.balance M.finite (corr_mark M.mark s) (corr_nonneg _ _)
    (M.correction_finite s) S.cut (M.corr_cap S R)
  have hh : Process Q N T ρ Zᶜ Zᵖ (logComp ρ s τ E) (logPair s τ (relJump E) (corrJump s E)) :=
    (hx.affine hy M.balance (-(1/9)) (1/9)).affine hz M.balance 1 1
  apply Process.drift (D := logComp ρ s τ E)
  · apply hh.jumps
    · refine ⟨S.cut.mark (like_mark M.mark s),?_⟩
      filter_upwards [M.change,hh.points.jumps] with w hw hj p hp hn
      exact (hj p hp hn).trans (combined_jump _ _ (Update.nn (hw p hp hn)))
    exact M.rule.mono fun _ h => combined_jump _ _ (Update.nn h)
  exact M.rule.mono fun _ h => combined_fee _ _ _ (Update.nn h)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signature_path
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signature

