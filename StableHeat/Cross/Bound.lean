import StableHeat.Cross.Limits

/-! Maximal bounds yield pathwise bounds on a countable time set. -/
noncomputable section
namespace StableHeat.Cross
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {D : Set ℝ} {E C : ℝ → Set Ω} {A : Set Ω} {s t u v a b : ℝ}
  {g : Ω → ℝ} {Y : ℝ → Ω → ℝ}


lemma avoid {B : ℕ → Set Ω} {r : ℕ → ℝ}
    (he : ∀ n, P.real (B n) ≤ r n) (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᵐ w ∂P, ∃ n, w ∉ B n := by
  apply ae_iff.mpr
  simp only [not_exists,not_not]
  suffices (P {w | ∀ n, w ∈ B n}).toReal = 0 from
    ((ENNReal.toReal_eq_zero_iff _).mp this).resolve_right (measure_ne_top _ _)
  refine le_antisymm (ge_of_tendsto' hr fun n => ?_) ENNReal.toReal_nonneg
  exact (measureReal_mono (s₁ := {w | ∀ i, w ∈ B i}) (s₂ := B n) (fun w hw => hw n)).trans (he n)

lemma Fair.bounded (h : Fair P ℱ D Y g) :
    ∀ᵐ w ∂P, ∃ n : ℕ, ∀ t ∈ D, 0 ≤ t → Y t w ≤ (n:ℝ)+1 := by
  have he (n : ℕ) := h.maximal (show (0:ℝ) < n+1 by positivity) 0
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (∫ w, g w ∂P)
  rw [zero_mul] at ht
  filter_upwards [avoid he ht] with w hw
  obtain ⟨n,hn⟩ := hw
  exact ⟨n,fun t hD ht => le_of_not_ge fun h' => hn ⟨t,hD,ht,h',mem_univ _⟩⟩

lemma small {Y : ℕ → ℝ → Ω → ℝ} {G : ℕ → Ω → ℝ}
    (h : ∀ n, Fair P ℱ D (Y n) (G n)) (hb : 0 < b)
    (he : Tendsto (fun n => ∫ w, G n w ∂P) atTop (𝓝 0)) :
    ∀ᵐ w ∂P, ∃ n : ℕ, ∀ t ∈ D, 0 ≤ t → Y n t w ≤ b := by
  have ht := he.const_mul (1/b)
  rw [mul_zero] at ht
  filter_upwards [avoid (fun n => (h n).maximal hb 0) ht] with w hw
  obtain ⟨n,hn⟩ := hw
  exact ⟨n,fun t hD ht => le_of_not_ge fun h' => hn ⟨t,hD,ht,h',mem_univ _⟩⟩

end StableHeat.Cross
