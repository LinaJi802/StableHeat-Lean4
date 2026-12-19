import checks.SplitByBoundedSums
import checks.BandFormula
import StableHeat.Dynkin.Conservation

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Joint Paper
variable {j : Side} {Q : Measure Record} {Z : Ω → Record} {f : ℝ → ℝ}
  {B : ℕ → ℕ}

lemma Side.probeLimit_meas (j : Side) (a T : ℝ) (B : ℕ → ℕ) :
    MeasurableSet {R | j.ProbeLimit a T B R} := by
  simp only [ProbeLimit,ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => MeasurableSet.iInter fun q => ?_
  exact measurableSet_tendsto_fun (l := atTop)
    (fun n => j.measurable_cutPayment a (probe_test k l) (sampleTime T q) (B n))
    (j.moutput (probe_test k l) 0 (sampleTime T q))

theorem segment_mass_time [IsProbabilityMeasure P] (h : Segment N μ X u T)
    (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ T) :
    Integrable (fun w => ∫ s in Ioc (0:ℝ) T, mass (X s w)) P ∧
    (∫ w, (∫ s in Ioc (0:ℝ) T, mass (X s w)) ∂P) = T*mass μ := by
  have he : (fun w => total (u w.2 w.1)) =ᵐ[SPDE.clock P 0 T] (fun w => mass (X w.2 w.1)) :=
    (h.slices le_rfl).mono fun _ hw => hw.total
  have hi := (h.total_integrable le_rfl).congr he
  have hm := (integral_congr_ae he).symm.trans (Dynkin.total_mean h ha le_rfl ht)
  unfold SPDE.clock at hi hm
  rw [integral_prod _ hi,sub_zero] at hm
  exact ⟨hi.integral_prod_left,hm⟩

def averaged (j : Side) (Q : Measure Record) (μ : State) :=
  Integrable (fun w => ∫ s in Ioc (0:ℝ) 1, mass (j.live Q s w)) Q.completion ∧
  (∫ w, (∫ s in Ioc (0:ℝ) 1, mass (j.live Q s w)) ∂Q.completion) = mass μ

theorem Conditioned.masses [IsProbabilityMeasure Q] (h : Conditioned a Q μ η) :
    averaged Side.high Q μ ∧ averaged Side.low Q η := by
  constructor
  · simpa only [averaged,one_mul] using segment_mass_time h.twin.high h.twin.ha zero_le_one
  · simpa only [averaged,one_mul] using segment_mass_time h.twin.low h.twin.ha zero_le_one

end StableHeat.Restart

#print axioms StableHeat.Restart.Side.probeLimit_meas
#print axioms StableHeat.Restart.segment_mass_time
#print axioms StableHeat.Restart.Conditioned.masses

