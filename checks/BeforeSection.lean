import checks.AffineLaw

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

def earlierSets (ℱ : Filtration ℝ m) (s : ℝ) :=
  {A : Set Ω | ∃ r < s, MeasurableSet[ℱ r] A}

@[instance_reducible] def history (ℱ : Filtration ℝ m) (s : ℝ) := MeasurableSpace.generateFrom (earlierSets ℱ s)

lemma history_le (ℱ : Filtration ℝ m) (s : ℝ) : history ℱ s ≤ m := by
  apply MeasurableSpace.generateFrom_le
  rintro A ⟨r,_,hA⟩
  exact ℱ.le r A hA

lemma history_pi (ℱ : Filtration ℝ m) (s : ℝ) : IsPiSystem (earlierSets ℱ s) := by
  rintro A ⟨u,hu,hA⟩ B ⟨v,hv,hB⟩ _
  exact ⟨max u v,max_lt hu hv,(ℱ.mono (le_max_left _ _) _ hA).inter
    (ℱ.mono (le_max_right _ _) _ hB)⟩

lemma history_insert (ℱ : Filtration ℝ m) (s : ℝ) :
    Measurable[history ℱ s,pred ℱ] (fun w => (s,w)) := by
  let _ := history ℱ s
  refine measurable_generateFrom ?_
  rintro _ ⟨r,A,hA,rfl⟩
  by_cases h : r < s
  · rw [show (fun w => (s,w)) ⁻¹' (Ioi r ×ˢ A) = A by ext; simp [h]]
    exact MeasurableSpace.measurableSet_generateFrom (show A ∈ earlierSets (m := m) ℱ s from ⟨r,h,hA⟩)
  rw [show (fun w => (s,w)) ⁻¹' (Ioi r ×ˢ A) = ∅ by ext; simp [h]]
  exact MeasurableSet.empty

lemma history_sample (hf : MarkTest ℱ F₀) (p : Mark) :
    Measurable[history ℱ p.1] (fun w => F₀ (w,p)) := by
  have hi := history_insert ℱ p.1
  unfold MarkTest at hf
  let _ := pred ℱ
  let _ := history ℱ p.1
  exact hf.comp (hi.prodMk (measurable_const (a := p.2)))

lemma Earlier.past_sample (h : Earlier ℱ X₀) (s : ℝ) :
    Measurable[history ℱ s] (X₀ s) := by
  unfold Earlier at h
  have hi := history_insert ℱ s
  let _ := pred ℱ
  let _ := history ℱ s
  exact h.comp hi

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.history_pi
#print axioms StableHeat.Growth.Sampling.Quadratic.history_sample
#print axioms StableHeat.Growth.Sampling.Quadratic.Earlier.past_sample

