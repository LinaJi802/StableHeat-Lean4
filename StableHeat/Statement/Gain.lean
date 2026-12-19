import StableHeat.Statement.Restriction
import StableHeat.Gain

/-! Lemma 4.1 for an ordered pair given only on the interval [0,1]. -/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {μ η : FiniteMeasure ℝ} {X Y : Process Ω} {u v : SpaceDensity Ω}
  {T : ℝ≥0}

structure OrderedPair (N : Rain a P 𝓖) (μ η : FiniteMeasure ℝ)
    (X Y : Process Ω) (u v : SpaceDensity Ω) : Prop where
  high : EquationOn 1 N μ X u
  low : EquationOn 1 N η Y v
  order : ∀ᵐ w ∂P, ∀ t ≤ 1, (Y t w : Measure ℝ) ≤ (X t w : Measure ℝ)

def massDifference (X Y : Process Ω) (t : ℝ) (w : Ω) : ℝ :=
  mass (X t.toNNReal w) - mass (Y t.toNNReal w)

def biasedLaw (P : Measure Ω) (X Y : Process Ω) (z : ℝ) :=
  P.withDensity fun w => ENNReal.ofReal (massDifference X Y 1 w / z)

omit m in
lemma difference_before {t : ℝ} (ht : t ≤ 1) :
    Growth.capital (stoppedState 1 X) (stoppedState 1 Y) t = massDifference X Y t := by
  have ht' : t ≤ ((1 : ℝ≥0) : ℝ) := ht
  funext w
  rw [Growth.capital,state_before ht',state_before ht']
  rfl

lemma shifted_eq (P : Measure Ω) (X Y : Process Ω) (z : ℝ) :
    Growth.shifted P (stoppedState 1 X) (stoppedState 1 Y) z = biasedLaw P X Y z := by
  simp only [Growth.shifted,Growth.bias,difference_before (le_refl (1:ℝ)),biasedLaw]

theorem OrderedPair.twin [IsProbabilityMeasure P] (h : OrderedPair N μ η X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) :
    Growth.Twin N.extend.toNoise μ η (stoppedState 1 X) (stoppedState 1 Y)
      (stoppedField 1 u) (stoppedField 1 v) := by
  refine ⟨ha,h.high.segment ha,h.low.segment ha,?_⟩
  filter_upwards [h.order] with w hw t _
  exact hw _ (min_le_right t.toNNReal 1)

lemma window_eq : Growth.window (1/32) 1 0 = fun y => exp (-y^2/32) := by
  ext y
  simp only [Growth.window,sub_zero,sqrt_one,div_one]
  congr 1
  ring
universe z

theorem gain {R L : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hR : 0 < R) (hL : 0 < L) :
    ∃ K > 0, ∃ b > 0,
      ∀ {Ω : Type z} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓖 : Filtration ℝ≥0 m} {N : Rain a P 𝓖} {μ η : State}
        {X Y : Process Ω} {u v : SpaceDensity Ω} {z : ℝ},
        OrderedPair N μ η X Y u v → mass μ - mass η = z → 0 < z → z ≤ b →
        (∫ y, exp (-y^2/32) ∂(η : Measure ℝ)) ≤ R →
        Integrable (fun y => y^2) ((μ : Measure ℝ) - (η : Measure ℝ)) →
        (∫ y, y^2 ∂((μ : Measure ℝ) - (η : Measure ℝ))) / z ≤ R →
        IsProbabilityMeasure (biasedLaw P X Y z) ∧
        Integrable (fun w => min (K+1) (log (massDifference X Y 1 w / z))) (biasedLaw P X Y z) ∧
        L ≤ ∫ w, min (K+1) (log (massDifference X Y 1 w / z)) ∂biasedLaw P X Y z := by
  obtain ⟨K,hK,b,hb,h⟩ := Growth.one_interval.{z} ha hp hR hL
  refine ⟨K,hK,b,hb,?_⟩
  intro Ω m P hP 𝓖 N μ η X Y u v z H he hz hzb hy hi h₂
  have heq : eval η (Growth.window (1/32) 1 0) ≤ R := by rwa [window_eq]
  simpa only [shifted_eq,difference_before (le_refl (1:ℝ))] using
    h (H := H.twin ha) ⟨hz,he⟩ hzb heq ⟨hi,(div_le_iff₀ hz).mp h₂⟩

end StableHeat.Statement
