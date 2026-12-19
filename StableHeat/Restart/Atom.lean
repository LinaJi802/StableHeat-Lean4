import StableHeat.Restart.State
import StableHeat.Picard.Order

/-! Adding a variable point mass to an initial state. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


def place (μ : State) (x w : ℝ) : State := μ + w.toNNReal • atom x

lemma place_raw (μ x w) :
    (place μ x w : Measure ℝ) = (μ : Measure ℝ) + ENNReal.ofReal w • Measure.dirac x := by
  rw [place,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_smul]
  rfl

lemma place_le (μ : State) (x w) : (μ : Measure ℝ) ≤ (place μ x w : Measure ℝ) := by
  rw [place_raw]
  exact Measure.le_add_right le_rfl

lemma place_zero (μ x) : place μ x 0 = μ := by simp [place]

lemma place_twice (μ x) {w : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) :
    place (place μ x w) x z = place μ x (w+z) := by
  apply FiniteMeasure.toMeasure_injective
  rw [place_raw,place_raw,place_raw,ENNReal.ofReal_add hw hz,add_smul,add_assoc]

lemma place_eval (μ x) {w : ℝ} (hw : 0 ≤ w) (hf : BB f) :
    eval (place μ x w) f = eval μ f + w * f x := by
  unfold eval
  rw [place_raw,integral_add_measure hf.integrable (hf.integrable.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    ENNReal.toReal_ofReal hw,smul_eq_mul,integral_dirac]

lemma place_mass (μ x) {w : ℝ} (hw : 0 ≤ w) :
    mass (place μ x w) = mass μ + w := by
  simpa using place_eval μ x hw (f := fun _ => 1) ⟨measurable_const,1,by simp⟩

lemma catom : Continuous atom := by
  rw [continuous_iff_continuousAt]
  intro x
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun x => eval (atom x) f) _ (𝓝 (eval (atom x) f))
  simp only [eval_atom]
  exact f.continuous.tendsto _

variable {E : Type*} [TopologicalSpace E] {m : E → State} {v w : E → ℝ}

lemma cplace (hm : Continuous m) (hx : Continuous v) (hw : Continuous w) :
    Continuous (fun i => place (m i) (v i) (w i)) :=
  hm.add ((show Continuous fun i => (w i).toNNReal by fun_prop).smul (catom.comp hx))

lemma mplace {E : Type*} [MeasurableSpace E] {m : E → State} {v w : E → ℝ}
    (hm : Measurable m) (hx : Measurable v) (hw : Measurable w) :
    Measurable (fun i => place (m i) (v i) (w i)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro A hA
  change Measurable (fun i => (place (m i) (v i) (w i) : Measure ℝ) A)
  simp only [place_raw,add_apply,smul_apply,smul_eq_mul]
  exact ((Measure.measurable_coe hA).comp (measurable_subtypeVal.comp hm)).add
    (hw.ennreal_ofReal.mul ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp hx)))

end StableHeat.Cut
