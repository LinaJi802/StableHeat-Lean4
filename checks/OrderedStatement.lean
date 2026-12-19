import checks.ScreeningStatement

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Ordered
variable {Ω : Type*} [m : MeasurableSpace Ω]

open scoped ContDiff in
/-- The weak equation on [0,T]. No global solution is required. The
compensated integral at each fixed time equals the displayed residual
in probability. The residual specifies the version used at every time. -/
def OnInterval (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ : State) (X : Path Ω) (v : Density Ω) (T : ℝ≥0) : Prop :=
  (∀ t ≤ T, Measurable[𝓕 t] (X t)) ∧
  (∀ᵐ w ∂P, IsCadlag (fun t => X (min t T) w)) ∧
  (∀ t ≤ T, ∀ w y, 0 ≤ v t w y) ∧
  Measurable[𝓕.predictable.prod inferInstance] (fun p : (ℝ≥0 × Ω) × ℝ =>
    if p.1.1 ≤ T then v p.1.1 p.1.2 p.2 else 0) ∧
  (∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), p.2 ≤ (T:ℝ) →
    (X p.2.toNNReal p.1 : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (v p.2.toNNReal p.1 y)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t ≤ T,
    Integral a P 𝓕 N t (fun w p => if p.1 ∈ Ioc 0 (t:ℝ) then
      φ p.2.1 * v p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 else 0)
      (fun w => (∫ y, φ y ∂(X t w : Measure ℝ)) - (∫ y, φ y ∂(μ : Measure ℝ)) -
        1/2 * ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y, deriv (deriv φ) y ∂(X s.toNNReal w : Measure ℝ))

def Pair (a : ℝ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : Ω → Measure Mark)
    (μ η : State) (X Y : Path Ω) (v w : Density Ω) : Prop :=
  OnInterval a P 𝓕 N μ X v 1 ∧ OnInterval a P 𝓕 N η Y w 1 ∧
    ∀ᵐ z ∂P, ∀ t ≤ 1, (Y t z : Measure ℝ) ≤ X t z

def amount (ν : State) : ℝ := ν.mass
def difference (X Y : Path Ω) (s : ℝ) (w : Ω) :=
  amount (X s.toNNReal w) - amount (Y s.toNNReal w)
def sizeBias (P : Measure Ω) (X Y : Path Ω) (z : ℝ) :=
  P.withDensity fun w => ENNReal.ofReal (difference X Y 1 w / z)
def normalized (μ η : State) (z : ℝ) :=
  ENNReal.ofReal (1 / z) • ((μ : Measure ℝ) - (η : Measure ℝ))

end Ordered
open Ordered

/-- The second moment is a nonnegative integral, so a divergent integral
cannot satisfy the upper bound merely by Lean's convention for Bochner integrals. -/
def Lemma41 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, power a ∈ Ioo (1:ℝ) (10/9) → ∀ R > 0, ∀ L > 0,
    ∃ K > 0, ∃ b > 0,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {μ η : State}
      {X Y : Path Ω} {v w : Density Ω} {z : ℝ},
      IsNoise a P 𝓕 N → Pair a P 𝓕 N μ η X Y v w →
      amount μ - amount η = z → 0 < z → z ≤ b →
      (∫ y, exp (-y^2/32) ∂(η : Measure ℝ)) ≤ R →
      (∫⁻ y, ENNReal.ofReal (y^2) ∂normalized μ η z) ≤ ENNReal.ofReal R →
      let Q := sizeBias P X Y z
      let g := fun t => min (K+1) (log (difference X Y 1 t / z))
      IsProbabilityMeasure Q ∧ Integrable g Q ∧ L ≤ ∫ t, g t ∂Q

open Scales in
def Lemma42 : Prop :=
  ∀ a ∈ Ioo (1:ℝ) 2, power a ∈ Ioo (1:ℝ) (10/9) → ∀ β > power a,
  ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0, ∀ d ≥ c, ∃ b > 0,
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} {N : Ω → Measure Mark} {μ η : State}
      {X Y : Path Ω} {v w : Density Ω} {J : ℕ} {z : ℝ},
      IsNoise a P 𝓕 N → Pair a P 𝓕 N μ η X Y v w →
      (μ : Measure ℝ) = (η : Measure ℝ) + ENNReal.ofReal z • Measure.dirac (0:ℝ) →
      c*grid J^power a ≤ z → z ≤ d*grid J^power a → screen a L 0 κ C J η →
      let Q := sizeBias P X Y z
      IsProbabilityMeasure Q ∧ 9/10 ≤ Q.real
        {w | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*b*(grid J+t)^β ≤ difference X Y t w}

end Manuscript

#print axioms Manuscript.Ordered.OnInterval
#print axioms Manuscript.Ordered.Pair
#print axioms Manuscript.Ordered.normalized
#print axioms Manuscript.Lemma41
#print axioms Manuscript.Lemma42

