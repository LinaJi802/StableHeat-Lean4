import checks.StoppedProduct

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

variable {f f' F₁ F₂ : ℝ → ℝ} {δ ε : ℝ}

/-- Control only past the floor at the *starting* point. No positivity is
imposed on the other endpoint of a jump. -/
structure Extension (δ : ℝ) (f f' F₁ F₂ : ℝ → ℝ) : Prop where
  meas : Measurable f
  value : Continuous F₁
  slope : Continuous F₂
  same : ∀ x, δ ≤ x → F₁ x = f x ∧ F₂ x = f' x
  estimate : ∃ C B, ∀ x, δ ≤ x → ∀ y,
    |F₁ y - F₁ x - F₂ x * (y-x)| ≤ C * (y-x)^2 ∧
    (F₁ y - F₁ x)^2 ≤ B * (y-x)^2

def diffStep (f : ℝ → ℝ) (X₀ : Track Ω) (J : Fee Ω) (q : Ω × Mark) :=
  f (pastValue X₀ q + J q) - f (pastValue X₀ q)

def ruleOffset (f' : ℝ → ℝ) (X₀ : Track Ω) (D : Fee Ω) (q : Ω × Mark) :=
  f' (pastValue X₀ q) * D q

lemma Process.extension [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (C₀ : Balance N Q T ρ) (hx : Process Q N T ρ X X₀ D J)
    (he : Extension δ f f' F₁ F₂)
    (hl : ∀ᵐ w ∂Q, ∀ l r, (0:ℝ) ≤ l → l ≤ r → r ≤ T →
      δ ≤ X l w ∨ X r w = X l w) :
    Process Q N T ρ (act F₁ X) (act F₁ X₀)
      (oneFee ρ (act F₂ X₀) (diffStep F₁ X₀ J) D J) (diffStep F₁ X₀ J) := by
  have hj : Changes Q N T (act F₁ X) (act F₁ X₀) (diffStep F₁ X₀ J) :=
    hx.points.pair hx.points hx.trace.past hx.trace.past
      (f := fun x _ => F₁ x) (he.value.comp continuous_fst).measurable
  obtain ⟨B,C,hh⟩ := he.estimate
  apply unary_rule C₀ hx (hx.trace.act he.value) hj (hx.trace.act he.slope) (C := B) (B := C)
  filter_upwards [hl] with w hw l r h₁ h₂ h₃
  rcases hw l r h₁ h₂ h₃ with hv|hv
  · exact hh _ hv (X r w)
  simp [act,linear,move,hv]

def FloorBefore (Q : Measure Ω) (τ : Ω → ℝ) (X : Track Ω) (δ : ℝ) :=
  ∀ᵐ w ∂Q, ∀ r ∈ Ico (0:ℝ) (τ w), δ ≤ X r w

lemma Comparison.floor [IsFiniteMeasure Q]
    (h : Comparison Q N T ρ τ X X₀ D U U₀ E I)
    (hc : Cutoff ℱ T τ) (hl : FloorBefore Q τ X δ) :
    ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) (τ w), δ ≤ X₀ r w := by
  filter_upwards [h.law.trace.left,h.current,h.prior,hl] with w ht he hp hf r hr
  rw [← hp _ hr]
  apply ge_of_tendsto (ht r ⟨hr.1,hr.2.trans (hc.range w).2⟩)
  filter_upwards [Ioo_mem_nhdsLT hr.1] with l hl
  have hh : l ∈ Ico (0:ℝ) (τ w) := ⟨hl.1.le,hl.2.trans_le hr.2⟩
  rw [he _ hh]
  exact hf _ hh

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Process.extension
#print axioms StableHeat.Growth.Sampling.Quadratic.Comparison.floor

