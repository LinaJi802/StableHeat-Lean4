import StableHeat.Solution

/-!
# Weak solutions up to a deterministic horizon

Only the adapted càdlàg path, a predictable field and the localizing
sequence are carried on the ambient time line. They may be extended
past the horizon by stopping the path and setting the field to zero.
The density identity and the stochastic equation are required only up
to and including the horizon.
-/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Filter Topology Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {τ : ℕ → Ω → ℝ}

def TestedUntil (N : Noise a P ℱ) (X : Path Ω) (u : Density Ω) (τ : ℕ → Ω → ℝ)
    (T : ℝ) : Prop :=
  ∀ n (φ : ℝ → ℝ), Test φ → ∀ s ≥ 0, ∀ t ≥ s, t ≤ T →
    IsIntegral N (∀ y, 0 ≤ φ y) s t (integrand a u φ (τ n) s t)
      (innovation X φ (τ n) s t)

structure Segment (N : Noise a P ℱ) (μ : State) (X : Path Ω) (u : Density Ω)
    (T : ℝ) : Prop where
  adapted : ∀ r ≥ 0, Measurable[ℱ r] (X r)
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun r => X (max r 0) ω)
  initial : ∀ᵐ ω ∂P, X 0 ω = μ
  nonneg : ∀ r ω y, 0 ≤ u r ω y
  predictable : Predictable ℱ u
  represents : ∀ᵐ w ∂P.prod (volume.restrict (Ioi (0:ℝ))), w.2 ≤ T →
    (X w.2 w.1 : Measure ℝ) = volume.withDensity fun y => ENNReal.ofReal (u w.2 w.1 y)
  equation : ∃ τ, Localization P ℱ X τ ∧ TestedUntil N X u τ T

lemma Solution.segment (h : Solution N μ X u) (T : ℝ) : Segment N μ X u T := by
  obtain ⟨τ,hl,he⟩ := h.equation
  exact ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,
    h.represents.mono fun _ hw _ => hw,τ,hl,fun n φ hf _ hs _ ht _ => he n φ hf _ hs _ ht⟩

lemma TestedUntil.shrink (he : TestedUntil N X u τ t) (hst : s ≤ t) :
    TestedUntil N X u τ s :=
  fun n φ hf _ hs _ ht hr => he n φ hf _ hs _ ht (hr.trans hst)

lemma Segment.shrink (h : Segment N μ X u t) (hst : s ≤ t) : Segment N μ X u s := by
  obtain ⟨τ,hl,he⟩ := h.equation
  exact ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,
    h.represents.mono fun _ hw hr => hw (hr.trans hst),τ,hl,he.shrink hst⟩

end StableHeat.SPDE
