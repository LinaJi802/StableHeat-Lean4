import checks.RoundedInnovation

noncomputable section
namespace StableHeat.Truncated
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Paper
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d s t r C : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {F : Poisson.Field Ω}
variable [IsProbabilityMeasure P]

def held (F : Poisson.Field Ω) (σ : Ω → ℝ) (s t : ℝ) (w : Ω) (p : Mark) :=
  if p.1 ≤ σ w then segmentField F s t w p else 0

omit m in
lemma rounded_limit (F : Poisson.Field Ω) (hst : s ≤ t) (σ : Ω → ℝ) (w : Ω) (p : Mark) :
    Tendsto (fun n => rounded F σ n s t w p) atTop (𝓝 (held F σ s t w p)) := by
  have he : held F σ s t w p = segmentField F s (max s (min t (σ w))) w p := by
    unfold held segmentField
    simp only [mem_Ioc]
    split_ifs <;> grind
  rw [he]
  have hl := upper_limit hst (σ w)
  apply tendsto_const_nhds.congr'
  by_cases h : p.1 ≤ max s (min t (σ w))
  · filter_upwards [hl.eventually self_mem_nhdsWithin] with n hn
    have hh := h.trans hn
    simp only [rounded,segmentField,mem_Ioc,h,hh]
  · filter_upwards [(hl.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds (not_le.mp h))]
      with n hn
    simp [rounded,segmentField,h,not_le.mpr hn]

omit m in
lemma rounded_le (F : Poisson.Field Ω) (σ : Ω → ℝ) (n) (hst : s ≤ t) (w : Ω) (p : Mark) :
    toll (rounded F σ n s t w p) ≤ toll (segmentField F s t w p) := by
  have ht := (upper_mem n hst (σ w)).2
  by_cases h : p.1 ∈ Ioc s (upperTime n s t (σ w))
  · simp [rounded,segmentField,h,show p.1 ∈ Ioc s t from ⟨h.1,h.2.trans ht⟩]
  simp only [rounded,segmentField,ite_eq_right h,toll,abs_zero,κ_zero]
  exact κ_nn _

omit [IsProbabilityMeasure P] in
lemma held_known (h : Known ℱ F) (hσ : IsStoppingTime ℱ (fun w => (σ w : WithTop ℝ))) :
    Known ℱ (held F σ s t) := by
  let _ := predict ℱ
  have hm : Measurable (uncurry (segmentField F s t)) := h.segment s t
  exact Measurable.ite (predictable_stop hσ) hm measurable_const

end StableHeat.Truncated

#print axioms StableHeat.Truncated.rounded_limit
#print axioms StableHeat.Truncated.rounded_le
#print axioms StableHeat.Truncated.held_known

