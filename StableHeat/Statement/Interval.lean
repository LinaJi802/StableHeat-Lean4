import StableHeat.Statement.Equation
import StableHeat.Paper.Grid

/-!
# The equation on a bounded time interval

Stopping the state and extending the density by zero are only conventions
for reading the regularity conditions on an ambient time line. Values of
the input after the specified terminal time do not enter any condition.
-/
noncomputable section
namespace StableHeat.Statement
open Real Set MeasureTheory ProbabilityTheory Filter Topology SPDE HalfLine
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m}
  {a : ℝ} {N : Rain a P 𝓖} {μ η : FiniteMeasure ℝ} {X Y : Process Ω} {u v : SpaceDensity Ω}
  {T : ℝ≥0}


def stoppedState (T : ℝ≥0) (X : Process Ω) : Path Ω := fun r => X (min r.toNNReal T)
def zeroAfter (T : ℝ≥0) (u : SpaceDensity Ω) : SpaceDensity Ω := fun t w y =>
  if t ≤ T then u t w y else 0
def stoppedField (T : ℝ≥0) (u : SpaceDensity Ω) : Density Ω := fun r => zeroAfter T u r.toNNReal

structure EquationOn (T : ℝ≥0) (N : Rain a P 𝓖) (μ : FiniteMeasure ℝ)
    (X : Process Ω) (u : SpaceDensity Ω) : Prop where
  adapted : ∀ t ≤ T, Measurable[𝓖 t] (X t)
  cadlag : ∀ᵐ w ∂P, IsCadlag (fun t => X (min t T) w)
  nonneg : ∀ t ≤ T, ∀ w y, 0 ≤ u t w y
  predictable : PredictableDensity 𝓖 (zeroAfter T u)
  represents : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0:ℝ))), p.2 ≤ (T:ℝ) →
    (X p.2.toNNReal p.1 : Measure ℝ) =
      volume.withDensity fun y => ENNReal.ofReal (u p.2.toNNReal p.1 y)
  equation : ∀ φ, Test φ → ∀ t ≤ T, Compensated N t (input a u φ t) (residual μ X φ t)

omit m in
lemma state_before {r : ℝ} (hr : r ≤ T) :
    stoppedState T X r = X r.toNNReal := by
  rw [stoppedState,min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr)]

omit m in
lemma field_before {r : ℝ} (hr : r ≤ T) :
    stoppedField T u r = u r.toNNReal := by
  funext w y
  exact ite_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr)

omit m in
lemma input_before {r : ℝ} (hr : r ≤ T) (φ : ℝ → ℝ) :
    (fun w p => if p.1 ∈ Ioc 0 r then
      φ p.2.1 * u p.1.toNNReal w p.2.1 ^ (1/a) * p.2.2 else 0) =
      Joint.source a (stoppedField T u) φ 0 r := by
  funext w p
  by_cases h : p.1 ∈ Ioc 0 r
  · change (if _ then _ else _) = (if _ then
      φ p.2.1 * (stoppedField T u p.1 w p.2.1) ^ (1/a) * p.2.2 else 0)
    rw [field_before (h.2.trans hr)]
  · simp [Joint.source,Joint.shape,h]

variable [IsProbabilityMeasure P]

lemma EquationOn.initial (h : EquationOn T N μ X u) : ∀ᵐ w ∂P, X 0 w = μ := by
  refine initial_ae fun φ hf => ?_
  have hi : Compensated N 0 (fun _ _ => 0) (residual μ X φ 0) := by
    have he : input a u φ 0 = fun _ _ => 0 := by funext w p; simp [input]
    simpa only [he] using h.equation φ hf 0 bot_le
  have hz : Compensated N 0 (fun _ _ => 0) (fun _ => 0) :=
    compensated_iff.mpr ((Poisson.LocalIntegral.zero _ _ _).prob le_rfl)
  filter_upwards [hi.unique hz] with w hw
  simpa [residual,eval,sub_eq_zero] using hw

lemma EquationOn.process (h : EquationOn T N μ X u) :
    Paper.ProcessOn P (extendTime 𝓖) μ (stoppedState T X) (stoppedField T u) T := by
  refine ⟨fun r _ => ?_,h.cadlag.mono (fun _ hw => cadlag_iff.mp hw),?_,?_,
    predictable_iff.mp h.predictable,?_⟩
  · exact (h.adapted _ (min_le_right r.toNNReal T)).mono (𝓖.mono (min_le_left _ _)) le_rfl
  · simpa only [state_before T.coe_nonneg,Real.toNNReal_zero] using! h.initial
  · intro r w y
    unfold stoppedField zeroAfter
    split
    · exact h.nonneg _ ‹_› _ _
    · exact le_rfl
  · filter_upwards [h.represents] with p hp hr
    rw [state_before hr,field_before hr]
    exact hp hr

theorem EquationOn.segment (h : EquationOn T N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    Segment N.extend.toNoise μ (stoppedState T X) (stoppedField T u) T := by
  apply h.process.segment ha
  intro φ hf r hr ht
  have hi := (compensated_iff.mp (h.equation φ hf r.toNNReal
    (Real.toNNReal_le_iff_le_coe.mpr ht))).toLocal
  unfold input residual at hi
  rw [Real.coe_toNNReal _ hr,input_before ht] at hi
  apply hi.congr
  filter_upwards [h.initial] with w hw
  unfold Joint.output drift lap eval
  rw [state_before ht,state_before T.coe_nonneg,Real.toNNReal_zero,hw]
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [state_before (hs.2.trans ht)]

end StableHeat.Statement
