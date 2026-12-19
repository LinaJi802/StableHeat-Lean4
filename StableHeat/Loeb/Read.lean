import Mathlib.MeasureTheory.Measure.Prokhorov
import StableHeat.Loeb.Transfer

/-! The evaluation σ-field of finite measures is determined by bounded continuous functions. -/
noncomputable section
namespace StableHeat.Loeb
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → FiniteMeasure E} {x : Sample Ω → FiniteMeasure E}


def readTest (f : E →ᵇ ℝ) (μ : FiniteMeasure E) := ∫ x, f x ∂(μ : Measure E)

lemma meval (f : E →ᵇ ℝ) : Measurable (readTest f) := by
  have he : readTest f = (fun μ : FiniteMeasure E =>
      (∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure E)).toReal -
        (∫⁻ x, ENNReal.ofReal (-f x) ∂(μ : Measure E)).toReal) :=
    funext fun _ => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f.integrable _)
  rw [he]
  exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp
    measurable_subtypeVal).ennreal_toReal.sub
    ((Measure.measurable_lintegral f.continuous.measurable.neg.ennreal_ofReal).comp
      measurable_subtypeVal).ennreal_toReal

def thick (A : Set E) (n : ℕ) : E →ᵇ ℝ :=
  (thickenedIndicator (δ := (1:ℝ) / (n+1)) Nat.one_div_pos_of_nat A).comp
    (fun r : ℝ≥0 => (r : ℝ)) (C := 1) (LipschitzWith.of_dist_le_mul (by
      intro x y; rw [NNReal.coe_one,one_mul]; exact le_rfl))

lemma thick_limit {A : Set E} (hA : IsClosed A) (μ : FiniteMeasure E) :
    Tendsto (fun n => ENNReal.ofReal (readTest (thick A n) μ)) atTop
      (𝓝 ((μ : Measure E) A)) := by
  have hh := tendsto_integral_thickenedIndicator_of_isClosed (μ : Measure E) hA
    (δs := fun n => (1:ℝ)/(n+1)) (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := (ENNReal.continuous_ofReal.tendsto _).comp hh
  rw [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hu
  exact hu

lemma measure_meas {f : Ω → FiniteMeasure E}
    (hf : ∀ g : E →ᵇ ℝ, Measurable (fun w => readTest g (f w))) : Measurable f := by
  have hc {A : Set E} (hA : IsClosed A) : Measurable (fun w => (f w : Measure E) A) :=
    measurable_of_tendsto_metrizable (fun n => (hf (thick A n)).ennreal_ofReal)
      (tendsto_pi_nhds.mpr fun w => thick_limit hA (f w))
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun A hA => ?_)
  change Measurable (fun w => (f w : Measure E) A)
  induction A,hA using MeasurableSpace.induction_on_inter
    ((BorelSpace.measurable_eq (α := E)).trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed with
  | empty => exact hc isClosed_empty
  | basic s hs => exact hc hs
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _)]
    exact (hc isClosed_univ).sub ih
  | iUnion s hd hs ih =>
    simp_rw [measure_iUnion hd hs]
    exact Measurable.tsum ih

lemma Tracks.read (h : Tracks P X x) (g : E →ᵇ ℝ) :
    Tracks P (fun n ω => readTest g (X n ω)) (fun w => readTest g (x w)) :=
  Eventually.mono h fun _ hw => FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hw g

end StableHeat.Loeb
