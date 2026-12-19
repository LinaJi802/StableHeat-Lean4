import checks.CompensatingLog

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

lemma Shield.band_bound (n) :
    ∀ᵐ q ∂roll Q a 0 T, bracket ρ' ((Jⁿ) n) q ≤ bracket ρ' Jᶜ q ∧
    |(Dⁿ) n q - Dᶜ q| ≤ 2 * bracket ρ' Jᶜ q := by
  filter_upwards [roll_time Q a 0 T,roll_event h.before a 0 T,hg] with q ht hw hq
  by_cases hs : s < q.2.1
  · by_cases hu : q.2.1 ≤ τ q.1
    · simp only [bracket,impulse,onBand,paidUntil,after,ite_eq_left hs,ite_eq_left hu]
      have hx : δ ≤ pastValue X₀ q := hw _ ⟨ht.1,hu⟩
      have he := gapFloor_pos (half_pos h.pos) n
      have hd : 2*εₙ n ≤ pastValue X₀ q := by
        have hi : εₙ n ≤ δ/2 := min_le_left .. 
        linarith
      have hb : (stepAt (εₙ n) X₀ J q)^2 ≤ (realLog ρ q)^2 ∧
          |stepAt (εₙ n) X₀ J q - realLog ρ q| ≤ 2*(realLog ρ q)^2 :=
        logStep_error he hd hq.1 hq.2
      refine ⟨mul_le_mul_of_nonneg_left hb.1 ENNReal.toReal_nonneg,?_⟩
      rw [stepBill_eq hq he (by linarith),logBill,sub_sub_sub_cancel_right,← mul_sub,
        abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact (mul_le_mul_of_nonneg_left hb.2 ENNReal.toReal_nonneg).trans_eq (by ring)
    simp [bracket,impulse,onBand,paidUntil,hu]
  simp [bracket,impulse,onBand,paidUntil,after,hs]

lemma Shield.band_limit :
    ∀ᵐ q ∂roll Q a 0 T, ∀ᶠ n in atTop, (Jⁿ) n q = Jᶜ q ∧ (Dⁿ) n q = Dᶜ q := by
  filter_upwards [roll_time Q a 0 T,roll_event h.before a 0 T,hg] with q ht hw hq
  by_cases hu : q.2.1 ≤ τ q.1
  · filter_upwards [log_local_limit hq h.pos (hw _ ⟨ht.1,hu⟩) ρ'] with n hn
    simp only [onBand,paidUntil,after,hn.1,hn.2,and_self]
  filter_upwards with n
  simp [onBand,paidUntil,hu]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.band_bound
#print axioms StableHeat.Growth.Sampling.Quadratic.Shield.band_limit

