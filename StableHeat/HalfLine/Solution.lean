import StableHeat.HalfLine.Integral
import StableHeat.HalfLine.Cadlag
import StableHeat.HalfLine.Predictable

/-! Definition 1.1 with ordinary nonnegative time, mathlib's Adapted, IsCadlag and predictable sigma-field. -/
noncomputable section
namespace StableHeat.HalfLine
open Set Real MeasureTheory ProbabilityTheory Function Filter Topology Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {𝓖 : Filtration ℝ≥0 m} {a s t : ℝ} {A : Set Ω}

abbrev Process (Ω : Type*) := ℝ≥0 → Ω → State

def input (a : ℝ) (u : SpaceDensity Ω) (f : ℝ → ℝ) (T : ℝ≥0) (w : Ω) (p : Mark) :=
  if p.1 ∈ Ioc 0 (T:ℝ) then f p.2.1 * u p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 else 0

structure Solves (R : Rain a P 𝓖) (μ : State) (X : Process Ω) (u : SpaceDensity Ω) : Prop where
  adapted : Adapted 𝓖 X
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => X t w)
  initial : ∀ᵐ w ∂P, X 0 w = μ
  nonneg : ∀ t w y, 0 ≤ u t w y
  predictable : PredictableDensity 𝓖 u
  represents : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))),
    (X p.2.toNNReal p.1 : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (u p.2.toNNReal p.1 y)
  equation : ∀ f, Test f → ∃ I : ℝ≥0 → Ω → ℝ,
    (∀ᵐ w ∂P, IsCadlag (fun t => I t w)) ∧
    (∀ t, Compensated R t (input a u f t) (I t)) ∧
    ∀ᵐ w ∂P, ∀ t, eval (X t w) f = eval μ f +
      (1/2:ℝ) * (∫ r in Ioc (0:ℝ) (t:ℝ), eval (X r.toNNReal w) (deriv (deriv f))) + I t w

variable [IsProbabilityMeasure P] {R : Rain a P 𝓖}
  {μ : State} {X : Process Ω} {u : SpaceDensity Ω}

theorem Solves.extend (h : Solves R μ X u) :
    Counting.Solves R.extend μ (fun t => X t.toNNReal) (fun t => u t.toNNReal) := by
  refine ⟨⟨fun t _ => h.adapted t.toNNReal,h.cadlag.mono (fun _ hc => cadlag_iff.mp hc),
    ?_,fun _ => h.nonneg _,predictable_iff.mp h.predictable,h.represents⟩,?_⟩
  · simpa only [Real.toNNReal_zero] using h.initial
  intro f hf
  obtain ⟨I,hI,hc,he⟩ := h.equation f hf
  refine ⟨fun t => I t.toNNReal,⟨hI.mono fun _ hw => cadlag_iff.mp hw,?_⟩,?_⟩
  · intro t ht
    have hi := compensated_iff.mp (hc t.toNNReal)
    unfold input at hi
    rw [Real.coe_toNNReal _ ht] at hi
    exact hi
  filter_upwards [he] with w hw t ht
  have hy := hw t.toNNReal
  rw [Real.coe_toNNReal _ ht] at hy
  exact hy

theorem solves_iff :
    Solves R μ X u ↔ Counting.Solves R.extend μ (fun t => X t.toNNReal) (fun t => u t.toNNReal) := by
  refine ⟨Solves.extend,fun h => ⟨?_,h.cadlag.mono (fun _ hc => cadlag_iff.mpr hc),
    ?_,?_,predictable_iff.mpr h.predictable,h.represents,?_⟩⟩
  · intro t
    have ha := h.adapted t t.coe_nonneg
    change Measurable[𝓖 (t:ℝ).toNNReal] (X (t:ℝ).toNNReal) at ha
    rwa [Real.toNNReal_coe] at ha
  · simpa only [Real.toNNReal_zero] using h.initial
  · intro t
    simpa only [Real.toNNReal_coe] using h.nonneg t
  intro f hf
  obtain ⟨I,⟨hc,hI⟩,he⟩ := h.equation f hf
  refine ⟨fun t => I t,?_,fun t => compensated_iff.mpr (hI t t.coe_nonneg),?_⟩
  · filter_upwards [hc] with w hw
    simpa using cadlag_down hw
  filter_upwards [he] with w hw t
  simpa only [Real.toNNReal_coe] using hw t t.coe_nonneg

end StableHeat.HalfLine

