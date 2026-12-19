import checks.FloorIntegral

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
include h hg
local notation "εₙ" => gapFloor (δ/2)
local notation "Jᶜ" => onBand s τ (realLog ρ)
local notation "Dᶜ" => onBand s τ (logBill ρ ρ')
local notation "Jⁿ" => fun n => onBand s τ (stepAt (εₙ n) X₀ J)
local notation "Dⁿ" => fun n => onBand s τ (stepBill ρ' (εₙ n) X₀ J)

theorem Shield.log_integral [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ') (hx : Process Q N T ρ' X X₀ (revised 1 ρ' 0 J) J)
    (hs : s ∈ Icc (0:ℝ) T) (hp : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, 0 < X r w)
    (hk : Integrable (bracket ρ' Jᶜ) (roll Q a 0 T)) :
    TerminalIntegral Q N T ρ'
      (residualAt a (logPart s X) (after s (logBill ρ ρ')) τ) Jᶜ := by
  have ht := h.step_law C₀ hx hs
  have hu := h.band_bound hg (s := s) (ρ' := ρ')
  have hv := h.band_limit hg (s := s) (ρ' := ρ')
  have hl : JumpLimit (roll Q a 0 T) ρ' (Jⁿ) Jᶜ := by
    refine ⟨hk,⟨_,hk,fun n => (hu n).mono fun _ hc => hc.1⟩,?_⟩
    filter_upwards [hv] with q hh
    exact Or.inr (tendsto_const_nhds.congr' (hh.mono fun _ hr => hr.1.symm))
  have ha := debit_converges (D := Dᶜ) (Dₙ := Dⁿ) (fun n => (ht n).1) (hk.const_mul 2)
    (fun n => (hu n).mono fun _ hc => hc.2) (hv.mono fun _ hc => hc.mono fun _ hu => hu.2)
  apply TerminalIntegral.limit C₀ hl _ (fun n => (ht n).2)
  filter_upwards [ha,h.log_exact s hp hs.1] with w h₁ h₂
  simp only [onBand,debit_cut h.cut] at h₁
  exact (tendsto_const_nhds.congr' (h₂.mono fun _ hn => hn.symm)).sub h₁

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.log_integral

