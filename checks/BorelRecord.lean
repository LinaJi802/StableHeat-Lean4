import checks.RecoverPath
import StableHeat.Forecast.Right

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

abbrev Sheet := ℚ → State
abbrev Layers := ℕ → FiniteMeasure Mark
abbrev Record := Sheet × Sheet × Layers

scoped instance sbSheet : StandardBorelSpace Sheet := inferInstance
scoped instance sbLayers : StandardBorelSpace Layers := inferInstance
scoped instance sbRecord : StandardBorelSpace Record := inferInstance

open TopologicalSpace in
def readState (V : Sheet) (t : ℝ) : State :=
  letI := upgradeIsCompletelyMetrizable State
  Skeleton.version V t

open TopologicalSpace in
def works (V : Sheet) :=
  letI := upgradeIsCompletelyMetrizable State
  Skeleton.regular V

theorem mworks : MeasurableSet {V | works V} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  exact Skeleton.regular_meas

theorem readState_cadlag (V : Sheet) : IsCadlag (readState V) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  exact Skeleton.cadlag V

theorem readState_joint : Measurable (uncurry readState) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  exact Joint.joint_right (X := fun t V => readState V t)
    (fun t => Skeleton.measurable_version t) (fun V => (readState_cadlag V).isRightContinuous)

theorem mreadState (t : ℝ) : Measurable (fun V => readState V t) :=
  readState_joint.comp (f := fun V => (V,t)) (measurable_id'.prodMk measurable_const)

def recordState (X : Path Ω) (w : Ω) : Sheet := fun q => X (max q 0) w

lemma mrecordState (hm : ∀ s ≥ 0, Measurable (X s)) : Measurable (recordState X) :=
  Measurable.of_eval fun _ => hm _ (le_max_right _ _)

omit m in
theorem recover {w : Ω} (hc : IsCadlag (fun t => X (max t 0) w)) :
    works (recordState X w) ∧ readState (recordState X w) = fun t => X (max t 0) w := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable State
  exact ⟨Skeleton.regular_of_cadlag hc,Skeleton.recovers hc⟩

end StableHeat.Restart

#print axioms StableHeat.Restart.readState_cadlag
#print axioms StableHeat.Restart.readState_joint
#print axioms StableHeat.Restart.recover

