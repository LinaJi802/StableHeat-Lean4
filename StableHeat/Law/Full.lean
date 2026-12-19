import StableHeat.Law.Push
import StableHeat.Stop.Solution

/-! The countable forecasts determine the density law from the process law. This removes all subsequences. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock Function
variable {T : ℝ} {D : Set ℝ} {j k : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {u : Density Ω}
  {U : Ω → ℝ × ℝ → ℝ}


def coordinatePath : Path SPDE.Sample :=
  fun t w => w ⟨max t 0,le_max_right _ _⟩

def decode (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (T : ℝ) (v : SPDE.Sample) :=
  pack T (panel (recover ha μ coordinatePath) v)

lemma decode_meas (ha : a ∈ Ioo (1:ℝ) 2) (μ T) : Measurable (decode ha μ T) := by
  let m := (inferInstance : MeasurableSpace SPDE.Sample)
  let ℱ : Filtration ℝ m := Filtration.const ℝ m le_rfl
  have hm (t) (_ : 0 ≤ t) : Measurable[ℱ t] (coordinatePath t) := measurable_pi_apply _
  exact pack_meas T (mpanel (recover_pred ha μ hm))

namespace Run
variable (R : Run a μ d)

lemma read_back (T) :
    (fun w => pack T (panel R.field w)) =ᵐ[Q a] decode R.ha μ T ∘ samples R.state := by
  filter_upwards [ae_all_iff.mpr (fun i => R.version (moment_nn i))] with w hw
  have he (j t) : R.state (Clock.past R.ha μ j t) w =
      R.X (Clock.past R.ha μ j t) (back a w) := hw (index R.ha μ j t)
  have hy : panel R.field w = panel (recover R.ha μ coordinatePath) (samples R.state w) := by
    ext z
    simp only [panel,field,Run.u,recover,forecast,sample,coordinatePath,samples,
      max_eq_left (past_nn _ _ _ _),← he]
    rfl
  exact congrArg (pack T) hy

lemma same {d' : ℕ → ℝ} (R' : Run a μ d') (T) : R.limitingLaw T = R'.limitingLaw T := by
  apply Subtype.ext
  change (Q a).map (fun w => pack T (panel R.field w)) =
    (Q a).map (fun w => pack T (panel R'.field w))
  rw [Measure.map_congr (R.read_back T),Measure.map_congr (R'.read_back T),
    ← Measure.map_map (decode_meas _ _ _) R.solution.sample_meas,
    ← Measure.map_map (decode_meas _ _ _) R'.solution.sample_meas,
    R.solution.same_law R'.solution R.ha]

end Run

theorem full_limit {E : Type*} [TopologicalSpace E] {X : ℝ → E} {x : E}
    (h : ∀ d : ℕ → ℝ, (∀ n, 0 < d n) → Tendsto d atTop (𝓝 0) →
      Tendsto (fun n => X (d n)) L (𝓝 x)) :
    Tendsto X (𝓝[>] 0) (𝓝 x) := by
  by_contra he
  obtain ⟨D,hD,hd⟩ := not_tendsto_iff_exists_frequently_notMem.mp he
  obtain ⟨d,hl,hk⟩ := exists_seq_forall_of_frequently
    (hd.and_eventually (eventually_mem_set.mpr self_mem_nhdsWithin))
  obtain ⟨n,hn⟩ := ((h d (fun n => (hk n).2) (hl.mono_right nhdsWithin_le_nhds)).eventually hD).exists
  exact (hk n).1 hn

theorem Run.full (R : Run a μ d) (T) :
    Tendsto (cutoffLaw a μ T) (𝓝[>] 0) (𝓝 (R.limitingLaw T)) := by
  refine full_limit fun e he hl => ?_
  let R' := Run.build R.ha μ he hl
  rw [R.same R' T]
  exact R'.approaches T

end StableHeat.Joint

