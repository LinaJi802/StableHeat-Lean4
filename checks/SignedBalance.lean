import checks.IntegralParts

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

variable {U U₀ V V₀ : Track Ω} {E M : Fee Ω} {q : Ω × Mark}

lemma mark_neg (h : MarkReal ℱ J) : MarkReal ℱ (-J) :=
  h.unary (f := fun x => -x) measurable_id'.neg

lemma receipt_part [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hj : MarkReal ℱ J)
    (hx : ∀ᵐ w ∂Q, ENNReal.ofReal (W w) = receipts N J 0 T w) :
    AEMeasurable (surplus W) Q ∧
    (∫⁻ w, ENNReal.ofReal (W w) ∂Q) = ∫⁻ q, ENNReal.ofReal (impulse ρ J q) ∂roll Q a 0 T := by
  have hm := (receipts_meas N hj T).mono (ℱ.le T) le_rfl
  refine ⟨hm.ennreal_toReal.aemeasurable.congr ?_,?_⟩
  · filter_upwards [hx] with w hw
    change (receipts N J 0 T w).toReal = max (W w) 0
    rw [← hw,ENNReal.toReal_ofReal']
  refine (lintegral_congr_ae hx).trans ((interval_balance C₀ le_rfl le_rfl hj.ofReal).trans ?_)
  exact lintegral_congr fun q => by
    rw [impulse,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hf q)]

lemma signed_balance [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hf : ∀ q, ρ q ≠ ∞) (hj : MarkReal ℱ J)
    (hp : ∀ᵐ w ∂Q, ENNReal.ofReal (W w) = receipts N J 0 T w)
    (hn : ∀ᵐ w ∂Q, ENNReal.ofReal (-W w) = receipts N (-J) 0 T w)
    (hl : ∀ᵐ w ∂Q, -B ≤ W w) (hk : Integrable W' Q)
    (hs : ∀ᵐ w ∂Q, SectionInt a T (impulse ρ J) w ∧ debit a T (impulse ρ J) w ≤ W' w) :
    Integrable (impulse ρ J) (roll Q a 0 T) ∧
    Centered Q (fun w => W w - debit a T (impulse ρ J) w) := by
  have h₁ := receipt_part C₀ hf hj hp
  have h₂ := receipt_part C₀ hf (mark_neg hj) (W := -W) hn
  rw [show impulse ρ (-J) = -impulse ρ J from funext fun q => by simp [impulse]] at h₂
  have hw : AEMeasurable W Q := by
    exact (h₁.1.sub h₂.1).congr (EventuallyEq.of_eq (surplus_decomp W).symm)
  have hd : Measurable (impulse ρ J) := C₀.meas.meas.ennreal_toReal.mul hj.meas
  have hm : Integrable (surplus (-W)) Q := by
    refine (integrable_const (max B 0)).mono' h₂.1.aestronglyMeasurable ?_
    filter_upwards [hl] with w hw
    rw [surplus,Real.norm_of_nonneg (le_max_right _ _),Pi.neg_apply]
    exact max_le_max (neg_le.mp hw) le_rfl
  have hi := signed_roll hd ((surplus_int hd.neg.aemeasurable).mpr
    (h₂.2.symm.trans_ne ((surplus_int hw.neg).mp hm))) hk hs
  obtain ⟨hu,he⟩ := move_parts hw hi h₁.2 h₂.2
  have hh := debit_integral hi
  exact ⟨hi,hu.sub hh.1,by rw [integral_sub hu hh.1,he,hh.2,sub_self]⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.mark_neg
#print axioms StableHeat.Growth.Sampling.Quadratic.receipt_part
#print axioms StableHeat.Growth.Sampling.Quadratic.signed_balance

