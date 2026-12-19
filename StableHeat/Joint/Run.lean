import StableHeat.Tight.Mass
import StableHeat.Loeb.Pointwise
import StableHeat.Joint.Noise

/-! All weak state limits live on the same space, even for different cutoffs or initial measures. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


lemma mass_lintegral {d : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (ht : 0 ≤ t) {A : Set ℝ} (hA : MeasurableSet A) :
    (∫⁻ ω, (Cut.state a d μ t ω : Measure ℝ) A ∂base a) = Cut.diffuse t μ A := by
  let f : ℝ → ℝ := A.indicator (fun _ => 1)
  have hf : BB f := ⟨measurable_const.indicator hA,1,fun y => by
    by_cases h : y ∈ A <;> simp [f,h]⟩
  have he (m : Measure ℝ) [IsFiniteMeasure m] :
      ENNReal.ofReal (∫ y, f y ∂m) = m A := by
    rw [show f = A.indicator 1 from rfl,integral_indicator_one hA,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← he (Cut.diffuse t μ),Cut.diffuse_dual μ ht hf,← Cut.heat_mean ha hd μ ht hf,
    ofReal_integral_eq_lintegral_ofReal (Cut.eval_int ha hd μ ht hf)
      (ae_of_all _ fun ω => eval_nn _ (fun y => indicator_nonneg (fun _ _ => zero_le_one) _))]
  exact lintegral_congr fun _ => (he _).symm

structure Run (a : ℝ) (μ : State) (d : ℕ → ℝ) where
  ha : a ∈ Ioo (1:ℝ) 2
  hd : ∀ n, 0 < d n
  vanishes : Tendsto d atTop (𝓝 0)
  X : Path Space
  adapted : ∀ t ≥ 0, Measurable[stages a t] (X t)
  tracks : ∀ t ≥ 0, Tracks (base a) (fun n => Cut.state a (d n) μ t) (X t)

namespace Run

def build (ha : a ∈ Ioo (1:ℝ) 2) (μ) (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0)) :
    Run a μ d := by
  have hi (t) (ht : 0 ≤ t) := Loeb.part ((flow a).le t)
    (P := base a) (ν := Cut.diffuse t μ) (fun n => Cut.adapted a (d n) μ t)
    (fun n _ hA => (mass_lintegral ha (hd n) μ ht hA).le)
  choose! X hm he using hi
  exact ⟨ha,hd,hl,X,hm,he⟩

variable (R : Run a μ d)

lemma meas (ht : 0 ≤ t) : Measurable (R.X t) :=
  (R.adapted t ht).mono ((stages a).le _) le_rfl

lemma initial : ∀ᵐ w ∂dist a, R.X 0 w = μ := by
  have hu := Loeb.points (fun n => Cut.initial R.ha (R.hd n) μ)
  filter_upwards [R.tracks 0 le_rfl,hu] with w hw he
  exact tendsto_nhds_unique hw (tendsto_const_nhds.congr'
    (Eventually.mono he fun _ h => Eq.symm h))

include R
lemma massUI (ht : 0 ≤ t) :
    UI (base a) (fun n ω => mass (Cut.state a (d n) μ t ω)) := by
  refine ⟨fun n => Cut.mass_meas.comp (Cut.mstate _ _ _ measurable_const measurable_id'),
    fun ε hε => ?_⟩
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).and
    ((Cut.tail_zero R.ha.1 t μ).eventually (ge_mem_nhds hε))).exists
  refine ⟨c⁻¹,(inv_pos.mpr hc).le,fun n => ?_⟩
  simp_rw [abs_of_nonneg (mass_nn _)]
  exact (Cut.excess_budget R.ha (R.hd n) μ ht le_rfl hc).bigger hc'

lemma evalUI (ht : 0 ≤ t) (hf : BB f) :
    UI (base a) (fun n ω => eval (Cut.state a (d n) μ t ω) f) := by
  obtain ⟨B,hB⟩ := hf.bound
  exact ((R.massUI ht).mul_const B).mono
    (fun n => (eval_meas hf).comp (Cut.mstate _ _ _ measurable_const measurable_id'))
    (fun n => ae_of_all _ fun ω => (bound_eval _ hB).trans (le_abs_self _))

lemma read (ht : 0 ≤ t) (hf : BB f) (hc : Continuous f) :
    Tracks (base a) (fun n ω => eval (Cut.state a (d n) μ t ω) f)
      (fun w => eval (R.X t w) f) :=
  (R.tracks t ht).map (φ := fun m => eval m f) (eval_continuous hc hf.bound.choose_spec)

end Run
end StableHeat.Joint
