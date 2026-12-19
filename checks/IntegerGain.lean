import checks.IntegerGainStatement
import checks.StopToInterval
import checks.VerifiedLower
import StableHeat.Statement.Gain

/-! The conclusion of Lemma 4.1 in the same finite-interval language as
Statement.gain, now following the two changes of law and Steps 1–5. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {a : ℝ}
universe z

theorem gain_at_each_integer {R L : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (_hR : 0 < R) (_hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓖 : Filtration ℝ≥0 m} {N : Rain a P 𝓖} {μ η : State}
        {X Y : Process Ω} {u v : SpaceDensity Ω} {z : ℝ},
        OrderedPair N μ η X Y u v → mass μ - mass η = z → 0 < z → z ≤ exp (-(n:ℝ)) →
        (∫ y, exp (-y^2/32) ∂(η : Measure ℝ)) ≤ R →
        Integrable (fun y => y^2) ((μ : Measure ℝ) - (η : Measure ℝ)) →
        (∫ y, y^2 ∂((μ : Measure ℝ) - (η : Measure ℝ))) / z ≤ R →
        IsProbabilityMeasure (biasedLaw P X Y z) ∧
        Integrable (fun w => min ((n:ℝ)+1) (log (massDifference X Y 1 w / z))) (biasedLaw P X Y z) ∧
        L < ∫ w, min ((n:ℝ)+1) (log (massDifference X Y 1 w / z)) ∂biasedLaw P X Y z := by
  filter_upwards [Growth.Sampling.integer_gain.{z} ha hp R L] with n h
  intro Ω m P hP 𝓖 N μ η X Y u v z H he hz hzb hy hi h₂
  have heq : eval η (Growth.window (1/32) 1 0) ≤ R := by rwa [window_eq]
  have hv := h (H := H.twin ha) ⟨hz,he⟩ hzb heq ⟨hi,(div_le_iff₀ hz).mp h₂⟩
  simp only [shifted_eq,difference_before (le_refl (1:ℝ))] at hv
  exact hv

end StableHeat.Statement

#print axioms StableHeat.Statement.gain_at_each_integer


