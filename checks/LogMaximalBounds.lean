import checks.LogAtEarlierStops
import checks.LogResidualPaths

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

local notation "Mᵣ" => martPart a (signedLog N s X Y E) (likeDrift ρ ρ₁ s E)
local notation "Mᵍ" => martPart a (logPart s X) (after s (logBill ρ ρ₁))


variable {U V : Ω → ℝ}
lemma GapModel.right_mart (hl : LogLimits Hʳ N T s σ ρ ρ₁ E U V) :
    ∀ᵐ w ∂Hʳ, rightUpTo Mᵣ σ w ∧ rightUpTo Mᵍ σ w := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  obtain ⟨ζ,hζ,h⟩ := hl.drift
  have h₁ := continuous_drift (D := likeDrift ρ ρ₁ s E) (a := a) R.cut ζ hζ
    (fun n => ((h n).2.2 _ (by simp)).1)
  have h₂ := continuous_drift (D := after s (logBill ρ ρ₁)) (a := a) R.cut ζ hζ
    (fun n => ((h n).2.2 (onBand s (ζ n) (logBill ρ ρ₁)) (by simp)).1)
  filter_upwards [h₁,h₂,S.history.ac.ae_le (M.logPart_right R),
    S.history.ac.ae_le (M.signed_right s)] with w hu hv ht hr
  refine ⟨right_adjusted ?_ hu,right_adjusted ht hv⟩
  intro r h'
  exact (hr _ ⟨h'.1,(h'.2.trans_le (R.cut.range w).2).le⟩).mono_left (right_before R.cut h')

theorem GapModel.maximal_bound {b₁ b₂ d₁ d₂ : ℝ}
    (hl : LogLimits Hʳ N T s σ ρ ρ₁ E U V)
    (h₁ : ∀ᵐ w ∂Hʳ, built (pace a (bracket ρ₁ (likeJump s E))) (σ w) w ≤ b₁)
    (h₂ : ∀ᵐ w ∂Hʳ, built (pace a (bracket ρ₁ (after s (realLog ρ)))) (σ w) w ≤ b₂)
    (hd : 0 < d₁) (hg : 0 < d₂) :
    (Hʳ).real (exceeds d₁ Mᵣ σ) ≤ b₁/d₁^2 ∧
    (Hʳ).real (exceeds d₂ Mᵍ σ) ≤ b₂/d₂^2 := by
  have := M.local_prob R hc hi
  have S := M.shift R hc hi
  have hr := M.right_mart R hc hi hl
  have hm := fun r (h : r ∈ Icc (0:ℝ) T) => M.mart_read R hc hi h
  constructor
  · refine maximum_probability (J := likeJump s E) S.tilted R.cut (fun r h => (hm r h).1)
      (hr.mono fun _ h => h.1) (fun τ ht he => M.like_until R hc hi ht he hl.first.energy) ?_ hd
    filter_upwards [h₁] with w hw
    rwa [cut_bracket,debit_cut R.cut]
  refine maximum_probability (J := after s (realLog ρ)) S.tilted R.cut (fun r h => (hm r h).2)
    (hr.mono fun _ h => h.2) (fun τ ht he => M.gap_until R hc hi ht he hl.second.energy) ?_ hg
  filter_upwards [h₂] with w hw
  rwa [cut_bracket,debit_cut R.cut]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.right_mart
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.maximal_bound

