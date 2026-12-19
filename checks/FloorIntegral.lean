import checks.LogOnBand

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

variable {ε : ℝ} {Q' : Measure Ω}

variable (h : Shield Q ℱ T τ X X₀ δ)
    (hg : ∀ᵐ q ∂roll Q a 0 T, multiplicativeGap X₀ J ρ q)
include h
local notation "εₙ" => gapFloor (δ/2)
local notation "Jᶜ" => onBand s τ (realLog ρ)
local notation "Dᶜ" => onBand s τ (logBill ρ ρ')
local notation "Jⁿ" => fun n => onBand s τ (stepAt (εₙ n) X₀ J)
local notation "Dⁿ" => fun n => onBand s τ (stepBill ρ' (εₙ n) X₀ J)

variable [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ') (hx : Process Q N T ρ' X X₀ (revised 1 ρ' 0 J) J)
include C₀ hx

theorem Shield.step_law (hs : s ∈ Icc (0:ℝ) T) (n) :
    Integrable ((Dⁿ) n) (roll Q a 0 T) ∧
    TerminalIntegral Q N T ρ' (residualAt a (logFloor s (εₙ n) X)
      (after s (stepBill ρ' (εₙ n) X₀ J)) τ) ((Jⁿ) n) := by
  have he := gapFloor_pos (half_pos h.pos) n
  have hd : 2*εₙ n ≤ δ := by
    linarith [show εₙ n ≤ δ/2 from min_le_left ..]
  have hu := h.floor_process C₀ hx he hd
  have hm := h.cut.mark (stepBill_mark C₀.meas he hx.trace.past hx.points.mark)
  have hi := after_int hm hu.mean.int s
  have ht := hu.tail C₀ hs hm
  rw [after_cut] at hi
  rw [after_cut,after_cut] at ht
  refine ⟨hi,ht.same ?_⟩
  filter_upwards [held_eq h.cut hx.trace] with w hw
  simp only [act,hw,min_eq_right (h.cut.range w).2,residualAt,logFloor,debit_cut h.cut,min_comm s]

omit C₀ hx [IsProbabilityMeasure P] [IsFiniteMeasure Q] in
lemma Shield.log_exact (s : ℝ) (hp : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, 0 < X r w)
    (hs : 0 ≤ s) :
    ∀ᵐ w ∂Q, ∀ᶠ n in atTop, logFloor s (εₙ n) X (τ w) w = logPart s X (τ w) w := by
  filter_upwards [hp] with w hw
  have ht := h.cut.range w
  have hv : min (τ w) s ∈ Icc (0:ℝ) T :=
    ⟨le_min ht.1 hs,(min_le_left _ _).trans ht.2⟩
  filter_upwards [gapFloor_small (δ/2) (hw _ ht),gapFloor_small (δ/2) (hw _ hv)] with n h₁ h₂
  simp only [logFloor,logPart,floorLog,max_eq_right h₁,max_eq_right h₂]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.step_law
#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.log_exact

