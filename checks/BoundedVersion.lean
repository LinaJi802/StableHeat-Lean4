import checks.DensityShift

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
variable {U U₀ M M₀ : Track Ω} {E : Fee Ω}

variable {Q' : Measure Ω} {ρ' : Ω × Mark → ℝ≥0∞} {Z : ℝ → Ω → ℝ≥0∞}
  {Z₀ : Track Ω} {p : Mark} {F₀ : Ω × Mark → ℝ≥0∞}

lemma bounded_copy (hw : Weight ℱ Q' s W) (Q : Measure Ω) :
    ∃ V, Weight ℱ Q s V ∧ W =ᵐ[Q'] V := by
  obtain ⟨B,hB⟩ := hw.bound
  let V := fun w => max (-|B|) (min |B| (W w))
  have hm : Measurable[ℱ s] V := by
    have he := hw.past
    let _ := ℱ s
    exact measurable_const.max (measurable_const.min he)
  have hn : ∀ w, |V w| ≤ |B| := fun w => abs_le.mpr
    ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩
  refine ⟨V,⟨hm,|B|,ae_of_all _ hn⟩,?_⟩
  filter_upwards [hB] with w h
  obtain ⟨hl,hr⟩ := abs_le.mp (h.trans (le_abs_self B))
  unfold V
  rw [min_eq_right hr,max_eq_right hl]

lemma value_congr (h : W =ᵐ[Q] W') (s t) (X : Track Ω) :
    value Q s t W X = value Q s t W' X := by
  apply integral_congr_ae
  filter_upwards [h] with w hw
  rw [hw]

lemma bill_congr (h : W =ᵐ[Q] W') (a s t) (D : Fee Ω) :
    bill Q a s t W D = bill Q a s t W' D := by
  apply integral_congr_ae
  filter_upwards [roll_event h a s t] with q hq
  rw [hq]

lemma section_expectation (Lw : PastLaw Q Q' ℱ T (high L))
    (hs : s ∈ Icc (0:ℝ) T) (hn : ∀ᵐ w ∂Q, 0 ≤ L s w)
    (hm : Measurable[ℱ s] W) (hi : Integrable (fun w => L s w * W w) Q) :
    (∫ w, W w ∂Q') = ∫ w, L s w * W w ∂Q := by
  refine (signed_density (f := L s) (R := Q) (R' := Q') ?_ hn
    (hm.mono (ℱ.le s) le_rfl) hi).2
  intro k hk
  exact Lw.test hs ((hk.comp hm).ennreal_ofReal)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bounded_copy
#print axioms StableHeat.Growth.Sampling.Quadratic.section_expectation

