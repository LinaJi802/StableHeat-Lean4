import checks.RelativeControl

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

def relDrift (ρ : Ω × Mark → ℝ≥0∞) (E : Fee Ω) (q : Ω × Mark) :=
  (ρ q).toReal * (log (1+E q) - E q/(1+E q))

lemma GapModel.ratio_process :
    Process Q N T ρ Uᶜ Uᵖ (paidUntil τ (relDrift ρ E)) (paidUntil τ (relJump E)) := by
  have hx := M.gap.stopped S.cut
  have hy := M.low.stopped S.cut
  obtain ⟨h₁,h₂⟩ := M.ratio_control S
  have hg := chain_rule M.balance hx hy (M.ratio_trace S) (M.ratio_changes S)
    (hx.trace.slope S.pos 1) (hy.trace.slope S.pos (-1)) h₁ h₂
  apply hg.drift
  filter_upwards [M.rule,roll_time Q a 0 T,roll_event S.before a 0 T,roll_event M.both a 0 T]
    with q hh ht hd hb
  obtain ⟨_,_,_,hc⟩ := hb
  have hv := (hc _ ht).2.1
  by_cases h : q.2.1 ≤ τ q.1
  · have hk := hd _ ⟨ht.1,h⟩
    have hu := Update.units hh (S.pos.trans_le hk) (S.pos.trans_le (hk.trans hv))
    simp only [pastValue,div_eq_mul_inv] at hu
    simp only [derived,pastValue,slope,heldAt,paidUntil,impulse,diffMark,relJump,relDrift,
      revised,ite_eq_right h.not_gt,ite_eq_left h,max_eq_right hk,max_eq_right (hk.trans hv),
      Pi.zero_apply,Pi.one_apply,ENNReal.toReal_one,div_eq_mul_inv]
    linear_combination -hu
  simp [derived,paidUntil,impulse,diffMark,h]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_process

