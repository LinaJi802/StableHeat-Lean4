import checks.DeterminingTests

noncomputable section
namespace StableHeat.Restart.Space
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open TopologicalSpace
open scoped BoundedContinuousFunction
variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- A cutoff of the complement of a ball. -/
def outside (n : ℕ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => max 0 (min 1 (‖x‖-n)),by fun_prop⟩ 1 (by
      intro x y
      dsimp
      rw [Real.dist_eq,abs_le]
      have h (z : E) := max_le (show (0:ℝ) ≤ 1 by norm_num) (min_le_left 1 (‖z‖-n))
      constructor <;> linarith [h x,h y,le_max_left 0 (min 1 (‖x‖-n)),
        le_max_left 0 (min 1 (‖y‖-n))])

omit [MeasurableSpace E] [BorelSpace E] [ProperSpace E] in
lemma range_outside (n : ℕ) (x : E) : outside n x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left 1 (‖x‖-n))⟩

def rem (μ : FiniteMeasure E) (n : ℕ) := Loeb.readTest (outside n) μ

omit [ProperSpace E] in
lemma rem_anti (μ : FiniteMeasure E) : Antitone (rem μ) := by
  intro m n h
  apply integral_mono ((outside n).integrable _) ((outside m).integrable _)
  exact fun x => max_le_max le_rfl (min_le_min le_rfl
    (sub_le_sub_left (Nat.cast_le.mpr h) _))

omit [ProperSpace E] in
lemma rem_zero (μ : FiniteMeasure E) : Tendsto (rem μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := (μ : Measure E))
    (F := fun n x => outside n x) (f := fun _ => 0) (fun _ => 1)
    (fun n => (outside n).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (range_outside n x).1]
      exact (range_outside n x).2)
  have hu (x : E) : Tendsto (fun n => outside n x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
    exact (max_eq_left ((min_le_right 1 _).trans (sub_nonpos.mpr hn))).symm
  simpa only [integral_zero] using! h (ae_of_all _ hu)

omit [ProperSpace E] in
lemma rem_bound (μ : FiniteMeasure E) (n : ℕ) :
    (μ : Measure E).real (Metric.closedBall (0:E) (n+1))ᶜ ≤ rem μ n := by
  rw [← setIntegral_one_eq_measureReal,← integral_indicator
    Metric.isClosed_closedBall.measurableSet.compl]
  refine integral_mono ((integrable_const (1:ℝ)).indicator
    Metric.isClosed_closedBall.measurableSet.compl) ((outside n).integrable _) ?_
  intro x
  by_cases h : x ∈ Metric.closedBall (0:E) (n+1)
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h)]
    exact (range_outside n x).1
  rw [indicator_of_mem (mem_compl h)]
  simp only [Metric.mem_closedBall,dist_zero_right,not_le] at h
  exact le_max_of_le_right (le_min le_rfl (by linarith))

abbrev Atlas := (ℕ × ℕ → ℝ) × ℝ × (ℕ → ℝ)

def coordinates (μ : FiniteMeasure E) : Atlas :=
  (fun i => Loeb.readTest (test i) μ, μ.mass, rem μ)

lemma injective : Function.Injective (coordinates (E := E)) := by
  intro μ ν h
  exact determines (fun i => congrArg (fun q : Atlas => q.1 i) h)

lemma continuous : Continuous (coordinates (E := E)) :=
  (continuous_pi fun i => FiniteMeasure.continuous_integral (test i)).prodMk
    ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).prodMk
      (continuous_pi fun i => FiniteMeasure.continuous_integral (outside i)))

end StableHeat.Restart.Space

#print axioms StableHeat.Restart.Space.rem_zero
#print axioms StableHeat.Restart.Space.rem_bound
#print axioms StableHeat.Restart.Space.injective
#print axioms StableHeat.Restart.Space.continuous

