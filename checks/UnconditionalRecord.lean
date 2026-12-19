import checks.ConditionalTwin
import Mathlib.Probability.HasCondDistrib
import checks.CoefficientExhaustion

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

variable [IsProbabilityMeasure P]

theorem record_law (N : Noise a P ℱ) (hx : Observed ℱ X) (hy : Observed ℱ Y) :
    Law a (P.map (encode N X Y)) := by
  let B : Ω → Unit := fun _ => ()
  have hb : Measurable B := measurable_const
  have he := (indepFun_iff_condDistrib_ae_eq_const (P := P)
    hb.aemeasurable (mencode N hx hy).aemeasurable).mp (indepFun_const_left () _)
  have hg := branch_good N hx hy (B := B) measurable_const
  obtain ⟨i,hi,he'⟩ := (hg.and he).exists
  unfold branch at hi
  rw [he',Kernel.const_apply] at hi
  exact hi

end StableHeat.Restart

#print axioms StableHeat.Restart.record_law

