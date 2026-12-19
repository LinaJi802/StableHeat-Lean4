import checks.EnergyIdentity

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

lemma value_diff (hw : Weight ℱ Q s W) (hv : Weight ℱ Q s W')
    (hi : Integrable (fun w => move X w s t) Q) :
    value Q s t (fun w => W w - W' w) X =
      value Q s t W X - value Q s t W' X := by
  unfold value
  simp_rw [sub_mul]
  exact integral_sub (hw.prod_int hi) (hv.prod_int hi)

lemma bill_diff (hw : Weight ℱ Q s W) (hv : Weight ℱ Q s W')
    (hi : Integrable D (roll Q a s t)) :
    bill Q a s t (fun w => W w - W' w) D =
      bill Q a s t W D - bill Q a s t W' D := by
  unfold bill
  simp_rw [sub_mul]
  exact integral_sub (hw.lift hi) (hv.lift hi)

theorem Mean.of_nonnegative [IsFiniteMeasure Q] (hx : Trace Q ℱ T X X₀)
    (hi : Integrable D (roll Q a 0 T))
    (he : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ W, Weight ℱ Q s W →
      (∀ᵐ w ∂Q, 0 ≤ W w) → value Q s t W X = bill Q a s t W D) :
    Mean Q ℱ a T X D := by
  refine ⟨hi,fun s t hs hst ht W hw => ?_⟩
  have heq : (fun w => max (W w) 0 - max (-W w) 0) = W := by
    funext w
    rcases le_total (W w) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  have h₁ := value_diff hw.plus hw.minus.plus (move_int hx hs hst ht)
  have h₂ := bill_diff hw.plus hw.minus.plus (hi.mono_measure (roll_le _ _ hs ht))
  rw [heq] at h₁ h₂
  rw [h₁,h₂,he s t hs hst ht _ hw.plus (ae_of_all _ fun _ => le_max_right _ _),
    he s t hs hst ht _ hw.minus.plus (ae_of_all _ fun _ => le_max_right _ _)]

lemma Mean.congr (h : Mean Q ℱ a T X D) [SFinite Q] (he : D =ᵐ[roll Q a 0 T] G) :
    Mean Q ℱ a T X G := by
  refine ⟨h.int.congr he,fun s t hs hst ht W hw => ?_⟩
  rw [h.law _ _ hs hst ht _ hw]
  apply integral_congr_ae
  filter_upwards [ae_mono (roll_le Q a hs ht) he] with q hq
  rw [hq]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.of_nonnegative
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.congr

