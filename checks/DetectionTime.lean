import checks.CrossingBoundary

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable (U : Twin N μ η X Y u v)
local notation "Mₜ" => capital X Y
include U

omit [IsProbabilityMeasure P] in
theorem stopping (b : ℝ) : IsStoppingTime ℱ (first Mₜ b) := by
  let _ := N.usual
  let _ := N.complete
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro r
  let E := ⋃ q : ℚ, ⋃ (_ : (q:ℝ) ∈ Icc 0 1 ∧ (q:ℝ) < r), {w | b < Mₜ q w}
  have hm : MeasurableSet[ℱ r] E := by
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => ?_
    exact measurableSet_lt measurable_const ((U.cap_read hq.1.1).mono (ℱ.mono hq.2.le) le_rfl)
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm ?_
  filter_upwards [U.high.cadlag,U.low.cadlag] with w h v
  simp only [E,Set.mem_ofPred_eq,Set.mem_iUnion,detect (capital_right h v),exists_prop]
  exact exists_congr fun _ => and_assoc.symm

omit [IsProbabilityMeasure P] in
theorem bounded (b : ℝ) : Bounded ℱ (clipped Mₜ b) := by
  refine ⟨?_,clipped_mem _ _⟩
  simp_rw [clipped_val]
  exact (stopping U b).min (isStoppingTime_const ℱ 1)

omit [IsProbabilityMeasure P] in
lemma hit_read (b : ℝ) :
    MeasurableSet[(bounded U b).stop.measurableSpace] {w | first Mₜ b w ≤ ↑(1:ℝ)} := by
  have hm := (stopping U b).measurableSet_stopping_time_le_min (isStoppingTime_const ℱ 1)
  rw [IsStoppingTime.measurableSet] at hm ⊢
  simp only [clipped_val]
  exact hm

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.stopping
#print axioms StableHeat.Growth.SourceStop.bounded
#print axioms StableHeat.Growth.SourceStop.hit_read

