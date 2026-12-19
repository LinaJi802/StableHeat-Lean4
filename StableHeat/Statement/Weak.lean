import StableHeat.Integrals.Process
import StableHeat.Statement.Equation

/-!
# Definition 1.1 with the stochastic integral on the right side

The integral is selected from its own construction, independently of the
state process X and independently of the equation. Uniqueness up to
indistinguishability makes the choice immaterial.
-/
noncomputable section
namespace StableHeat.HalfLine
open Real Set MeasureTheory ProbabilityTheory Filter Topology Function Poisson SPDE
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {R : Rain a P 𝓖} {μ : State} {X : Process Ω} {u : SpaceDensity Ω}
  {φ : ℝ → ℝ} {T : ℝ≥0}

def stochasticIntegral (R : Rain a P 𝓖) (u : SpaceDensity Ω) (φ : ℝ → ℝ) :
    ℝ≥0 → Ω → ℝ := Classical.epsilon (IntegralProcess R u φ)

variable [IsProbabilityMeasure P]

theorem DensityPath.well_defined (h : DensityPath P 𝓖 μ X u) (R : Rain a P 𝓖)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test φ) :
    IntegralProcess R u φ (stochasticIntegral R u φ) := by
  obtain ⟨I,_,hi,_⟩ := h.cadlag_integral R ha hf
  exact Classical.epsilon_spec (p := IntegralProcess R u φ) ⟨I,hi⟩

open scoped ContDiff in
def WeakEquation (R : Rain a P 𝓖) (μ : FiniteMeasure ℝ)
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  DensityPath P 𝓖 μ X u ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ᵐ w ∂P, ∀ t : ℝ≥0,
    (∫ y, φ y ∂(X t w : Measure ℝ)) = (∫ y, φ y ∂(μ : Measure ℝ)) +
      (1/2:ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ)) +
      stochasticIntegral R u φ t w

theorem weakEquation_iff (ha : a ∈ Ioo (1:ℝ) 2) :
    WeakEquation R μ X u ↔ Solves R μ X u := by
  constructor
  · rintro ⟨h,he⟩
    refine ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,h.represents,fun φ hf => ?_⟩
    have hi := h.well_defined R ha hf
    exact ⟨_,hi.1,hi.2,he φ hf.1 hf.2⟩
  · intro h
    refine ⟨h.densityPath,fun φ hf hk => ?_⟩
    have hi := h.densityPath.well_defined R ha (show Test φ from ⟨hf,hk⟩)
    obtain ⟨I,hc,hI,he⟩ := h.equation φ ⟨hf,hk⟩
    filter_upwards [he,hi.unique (J := I) ⟨hc,hI⟩] with w hw hw' t
    rw [hw' t]
    exact hw t

theorem fixed_times_iff (ha : a ∈ Ioo (1:ℝ) 2) :
    Statement.Equation R μ X u ↔ WeakEquation R μ X u :=
  Statement.equation_iff.trans (weakEquation_iff ha).symm

end StableHeat.HalfLine
