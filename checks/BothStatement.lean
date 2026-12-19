import checks.GeometricStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

def bar (f : ℝ → ℝ) := ∫ z, f z * heat 1 z

def retained (f g : ℝ → ℝ) (z : ℝ) :=
  |bar f - bar g| < (bar f+bar g)/2 ∨ (bar f - bar g) * (f z - g z) ≤ 0

open scoped Classical in
def remaining (a : ℝ) (f g : ℝ → ℝ) :=
  if bar f + bar g = 0 then 0 else
    (bar f + bar g) ^ (1-a) * ∫ z, if retained f g z then
      heat 1 z ^ a * |f z ^ (1/a) - g z ^ (1/a)| ^ a else 0

def smallTotal {Ω : Type*} (a K h : ℝ) (u₀ v : Density Ω) (w : Site Ω) :=
  let f := zoom a h u₀ w
  let g := zoom a h v w
  if bar f + bar g ≤ K then remaining a f g else 0

/-- Lemma 2.9, valid at every positive scale h. -/
def Lemma29 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ F, Profile a F → ∀ φ, Eigenfunction a F φ →
  ∀ μ : State, ∀ τ > 0, ∀ T > τ,
  ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω},
    IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X u₀ → Solution a P 𝓕 N μ Y v →
    ∀ K ≥ 1, ∀ ξ > 0, ∃ C > 0, ∀ h > 0,
    ENNReal.ofReal (h^(-rho a)) *
      (∫⁻ w, ENNReal.ofReal (smallTotal a K h u₀ v w) ∂averageMeasure P τ T) ≤
        ENNReal.ofReal ξ + ENNReal.ofReal C * geometric P τ T a F φ u₀ v h

end Manuscript

#print axioms Manuscript.Lemma29

