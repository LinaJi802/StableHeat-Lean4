import checks.MeasureReadings

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l u m : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}

def boxAverage (H : Bounds) (a L η : ℝ) (J : ℕ) (X : Lone 2) :=
  ∫ v in box, taper H η J (fromFields a L J X v) ∂spacetime

lemma boxAverage_range (H a L η J X) : boxAverage H a L η J X ∈ Icc (0:ℝ) (1/2) := by
  let := box_finite
  refine ⟨integral_nonneg fun _ => (taper_range ..).1,?_⟩
  refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => (taper_range ..).1)
    (integrable_const (1:ℝ)) (ae_of_all _ fun _ => (taper_range ..).2)) ?_
  rw [setIntegral_const,smul_eq_mul,mul_one,measureReal_def,box_mass,ENNReal.toReal_ofReal (by norm_num)]

theorem boxAverage_cont (hL : 0 ≤ L) (H a η J) :
    Continuous (boxAverage H a L η J) := by
  let := box_finite
  rw [continuous_iff_continuousAt]
  intro X
  by_contra h
  obtain ⟨D,hD,hb⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨V,hv,hV⟩ := exists_seq_forall_of_frequently hb
  obtain ⟨k,_,he⟩ := (readings_in_measure hv hL a J (taper_cont H η J)).exists_seq_tendsto_ae
  have hu : Tendsto (fun n => boxAverage H a L η J (V (k n))) atTop
      (𝓝 (boxAverage H a L η J X)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((taper_cont H η J).measurable.comp
        (fromFields_meas a L J (V (k n)))).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun v => ?_) ?_
    · rw [Real.norm_eq_abs,abs_of_nonneg (taper_range ..).1]
      exact (taper_range ..).2
    exact he
  obtain ⟨n,hn⟩ := (hu.eventually hD).exists
  exact hV (k n) hn

open scoped BoundedContinuousFunction

def boxTest (hL : 0 ≤ L) (H : Bounds) (a η : ℝ) (J : ℕ) : Lone 2 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (boxAverage_cont hL H a η J) (1/2)
    fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (boxAverage_range ..).1]
      exact (boxAverage_range ..).2

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.boxAverage_range
#print axioms StableHeat.Selection.Randomized.boxAverage_cont
#print axioms StableHeat.Selection.Randomized.boxTest

