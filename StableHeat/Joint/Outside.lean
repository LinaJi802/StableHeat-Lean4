import StableHeat.Cross.Bound
import StableHeat.Joint.Martingale

/-! Spatial tail probes for compact containment, by symmetry of the heat kernel. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


def outside (n : ℕ) (x : ℝ) := min (max (|x| - (n:ℝ)) 0) 1

lemma outside_nn (n x) : 0 ≤ outside n x := le_min (le_max_right _ _) zero_le_one
lemma outside_le (n x) : outside n x ≤ 1 := min_le_right _ _
lemma outside_cont (n) : Continuous (outside n) := by unfold outside; fun_prop
lemma outside_bb (n) : BB (outside n) :=
  BB.of_nonneg (outside_cont n).measurable (outside_nn n) (outside_le n)

lemma outside_small (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun n => ∫ x, outside n x ∂ν) atTop (𝓝 0) := by
  have he : (∫ _ : ℝ, (0:ℝ) ∂ν) = 0 := integral_zero _ _
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (outside_bb n).meas.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by
      rw [norm_eq_abs,abs_of_nonneg (outside_nn _ _)]; exact outside_le _ _) (ae_of_all _ fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  rw [outside,max_eq_right (sub_nonpos.mpr hn),min_eq_left zero_le_one]

lemma outside_half {n : ℕ} {x : ℝ} (hx : (n:ℝ)+1 < |x|) (t) :
    1 ≤ 2 * P t (outside n) x := by
  let F := fun y => outside n (x + √t*y)
  have hi : Integrable F Form.m := (outside_bb n).integral _ _
  have hg : MeasurePreserving (fun y : ℝ => -y) Form.m Form.m :=
    ⟨measurable_neg,by simp [Form.m,ProbabilityTheory.gaussianReal_map_neg]⟩
  have hu : (∫ y, F (-y) ∂Form.m) = ∫ y, F y ∂Form.m := by
    conv_rhs => rw [← hg.map_eq]
    exact (integral_map hg.measurable.aemeasurable
      (by rw [hg.map_eq]; exact hi.1)).symm
  rw [two_mul]
  change 1 ≤ (∫ y, F y ∂Form.m) + ∫ y, F y ∂Form.m
  nth_rw 2 [← hu]
  have hi' : Integrable (fun y => F (-y)) Form.m := hg.integrable_comp_of_integrable hi
  rw [← integral_add hi hi']
  have hh (z : ℝ) (h : (n:ℝ)+1 ≤ |z|) : 1 ≤ outside n z :=
    le_min (le_max_of_le_left (by linarith)) le_rfl
  have he := integral_mono (integrable_const (μ := Form.m) (1:ℝ))
    (hi.add hi') (fun y => show 1 ≤ F y + F (-y) from by
      have hu : |x| ≤ |x+√t*y| ∨ |x| ≤ |x+√t*(-y)| := by
        rw [mul_neg,← sub_eq_add_neg]
        rcases le_total 0 x with h|h
        · rw [abs_of_nonneg h]
          by_cases ht : 0 ≤ √t*y
          · exact Or.inl ((le_add_of_nonneg_right ht).trans (le_abs_self _))
          · exact Or.inr ((show x ≤ x-√t*y by linarith).trans (le_abs_self _))
        · rw [abs_of_nonpos h]
          by_cases ht : 0 ≤ √t*y
          · exact Or.inr ((show -x ≤ -(x-√t*y) by linarith).trans (neg_le_abs _))
          · exact Or.inl ((show -x ≤ -(x+√t*y) by linarith).trans (neg_le_abs _))
      exact hu.elim (fun h => (hh _ (hx.le.trans h)).trans (le_add_of_nonneg_right (outside_nn _ _)))
        (fun h => (hh _ (hx.le.trans h)).trans (le_add_of_nonneg_left (outside_nn _ _))))
  simpa only [integral_const,probReal_univ,one_smul,Pi.add_apply] using he

lemma outside_bound (n : ℕ) (t) (ν : State) :
    (ν : Measure ℝ).real (Icc (-((n:ℝ)+1)) ((n:ℝ)+1))ᶜ ≤ 2 * eval ν (P t (outside n)) := by
  rw [← integral_indicator_one measurableSet_Icc.compl,eval,← integral_const_mul]
  refine integral_mono ((integrable_const _).indicator measurableSet_Icc.compl)
    (((outside_bb n).propagate t).integrable.const_mul _) (fun x => ?_)
  by_cases h : x ∈ Icc (-((n:ℝ)+1)) ((n:ℝ)+1)
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h)]
    exact mul_nonneg (by norm_num) (P_nonneg (outside_nn _) _ _)
  rw [indicator_of_mem (mem_compl h)]
  exact outside_half (lt_of_not_ge (fun hh => h (abs_le.mp hh))) _

end StableHeat.Joint
