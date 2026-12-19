import checks.ZoomEquation

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)

open Joint Paper

variable [IsProbabilityMeasure P]

lemma clock_bounds (ht : D.clock 1 ≤ T) (hr : r ∈ Icc (0:ℝ) 1) :
    D.clock r ∈ Icc D.S T :=
  ⟨by simpa using D.mono.monotone hr.1,(D.mono.monotone hr.2).trans ht⟩

theorem evolution (H : Evolution N X u T) (ht : D.clock 1 ≤ T) :
    Evolution (D.noise N) (D.path X) (D.field u) 1 := by
  refine ⟨D.input H.toInput ht,?_⟩
  intro f hf r hr hu
  have hh := D.clock_bounds ht ⟨hr,hu⟩
  have he := (H.equation _ (D.valid hf)).increment (D.valid hf) H.cadlag D.hS hh.1 hh.2
  have hi := D.integral he (fun _ _ hp => ite_eq_right (fun h => h.1.not_ge hp))
  rw [D.source_eq H.nonneg] at hi
  exact hi.congr (H.cadlag.mono fun _ hc => (D.output_eq hf hc r).symm)

/-- The two rescaled processes live on the original probability space,
with the same transformed noise and a random starting state at time zero. -/
theorem randomTwin (H : Growth.Twin N μ η X Y u v) (ht : D.S+D.h ≤ 1) :
    RandomTwin (D.noise N) (D.path X) (D.path Y) (D.field u) (D.field v) := by
  have hu : D.clock 1 ≤ 1 := D.clock_one.trans_le ht
  refine ⟨D.ha,D.evolution (evolution_of_segment H.high D.ha) hu,
    D.evolution (evolution_of_segment H.low D.ha) hu,?_⟩
  filter_upwards [H.order] with w hw r hr
  exact D.state_order (hw (D.clock r) ⟨D.clock_nn hr.1,(D.clock_bounds hu hr).2⟩)

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.clock_bounds
#print axioms StableHeat.Restart.Zoom.evolution
#print axioms StableHeat.Restart.Zoom.randomTwin

