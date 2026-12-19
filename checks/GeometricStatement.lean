import checks.DensityStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

/-- A positive, normalized, classical representative of the form minimizer.
Equality of two such representatives below is pointwise. -/
def Eigenfunction (a : ℝ) (F φ : ℝ → ℝ) : Prop :=
  ∃ v, UnitVector φ v ∧ energy a F φ v = Λ a ∧
    ∀ x, 0 < φ x ∧ HasDerivAt φ (v x) x ∧
      HasDerivAt v (x*v x + 2*(potential a F x-Λ a)*φ x) x

def levy (a : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity fun z =>
    ENNReal.ofReal (a*(a-1)/Gamma (2-a) * z^(-1-a))

def weightMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (exp (-√(1+x^2)))

abbrev Site (Ω : Type*) := ℝ × ℝ × Ω

def averageMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T : ℝ) :=
  weightMeasure.prod ((volume.restrict (Ioc τ T)).prod P)

def zoom {Ω : Type*} (a h : ℝ) (v : Density Ω) (w : Site Ω) (z : ℝ) :=
  h^(-gamma a) * v w.2.1.toNNReal w.2.2 (w.1+√h*z)

def weightedGround (φ : ℝ → ℝ) (z : ℝ) := exp (-(z^2)/2)*φ z

def against (k f : ℝ → ℝ) := ∫ z, k z * f z

def jumpFactor (a : ℝ) (F G k : ℝ → ℝ) (z l : ℝ) :=
  exp (-(F z * k z^(1/a) * l)) * (1 + G z * k z^(1/a) * l / against k G)

def discrepancy (a : ℝ) (F G f g : ℝ → ℝ) : ℝ≥0∞ :=
  if 0 < against f G * against g G then
    ENNReal.ofReal (exp (-(against f F + against g F)/2) * √(against f G * against g G)) *
      ∫⁻ z, ENNReal.ofReal
        ((√(jumpFactor a F G f z.1 z.2) - √(jumpFactor a F G g z.1 z.2))^2)
        ∂(volume : Measure ℝ).prod (levy a)
  else 0

def geometric {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ T a : ℝ)
    (F φ : ℝ → ℝ) (u₀ v : Density Ω) (h : ℝ) :=
  ENNReal.ofReal (h^(-rho a)) *
    ∫⁻ w, discrepancy a F (weightedGround φ) (zoom a h u₀ w) (zoom a h v w)
      ∂averageMeasure P τ T

def Lemma28 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, ∀ F, Profile a F →
    (∃! φ, Eigenfunction a F φ) ∧
    ∀ φ, Eigenfunction a F φ → ∀ μ : State, ∀ τ > 0, ∀ T > τ,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {X Y : Path Ω} {u₀ v : Density Ω},
      IsNoise a P 𝓕 N → Solution a P 𝓕 N μ X u₀ → Solution a P 𝓕 N μ Y v →
      (∫⁻ h in Ioc (0:ℝ) 1, ENNReal.ofReal h⁻¹ * geometric P τ T a F φ u₀ v h) < ⊤

end Manuscript

#print axioms Manuscript.Eigenfunction
#print axioms Manuscript.Lemma28

