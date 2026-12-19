import StableHeat.Heat.Data
import StableHeat.Heat.Stein
import StableHeat.SPDE.Smooth

/-! The generator of the Gaussian heat semigroup on bounded smooth tests. -/
noncomputable section
namespace StableHeat.SPDE.Smooth
open Set MeasureTheory Real Filter Topology Heat
open Form (m)
variable {f : ℝ → ℝ} {t : ℝ}

lemma bb (h : Smooth f) : BB f := by
  obtain ⟨B,_,hb⟩ := h.bounded
  exact ⟨h.smooth.continuous.measurable,B,fun x => (hb x).1⟩

lemma lap_bb (h : Smooth f) : BB (lap f) := by
  obtain ⟨B,_,hb⟩ := h.bounded
  exact ⟨h.lap_cont.measurable,B,fun x => (hb x).2.2⟩

lemma expectation (h : Smooth f) (ht : 0 < t) (x) :
    (∫ y, 1/(2*√t) * (y * deriv f (x + √t*y)) ∂m) = 1/2 * P t (lap f) x := by
  have hm : Measurable (fun y => x + √t*y) := by fun_prop
  obtain ⟨B,_,hb⟩ := h.bounded
  have hf : BB (fun y => deriv f (x + √t*y)) :=
    ⟨h.diff'.continuous.measurable.comp hm,B,fun _ => (hb _).2.1⟩
  have hg : BB (fun y => lap f (x + √t*y)) :=
    ⟨h.lap_cont.measurable.comp hm,B,fun _ => (hb _).2.2⟩
  have hs := sqrt_pos_of_pos ht
  rw [integral_const_mul,stein hf (hg.scale (√t)),integral_const_mul,P]
  · field_simp
  · intro y
    have d := (h.diff' (x+√t*y)).hasDerivAt.comp y
      (((hasDerivAt_id' y).const_mul (√t)).const_add x)
    simpa only [Function.comp_def,mul_one,one_mul,lap,mul_comm] using d

theorem heat_deriv (h : Smooth f) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => P s f x) (1/2 * P t (lap f) x) t := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  let C := 1/(2*√(t/2))
  let H := fun s y => 1/(2*√s) * (y * deriv f (x + √s*y))
  have hn : Ioi (t/2) ∈ 𝓝 t := lt_mem_nhds (by linarith)
  have hd := h.diff'.continuous
  rw [← h.expectation ht x]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := m)
    (F := fun s y => f (x + √s*y)) (F' := H) hn
    (.of_forall fun s => (h.bb.integral s x).aestronglyMeasurable)
    (h.bb.integral t x) (Continuous.aestronglyMeasurable (by unfold H; fun_prop))
    (.of_forall fun y s hs => ?_) ((gaussian_id.abs.mul_const B).const_mul C)
    (.of_forall fun y s hs => ?_)).2
  · change t/2 < s at hs
    have hp : 0 < s := by linarith
    rw [Real.norm_eq_abs]
    unfold H
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1/(2*√s) by positivity),abs_mul]
    exact mul_le_mul (show 1/(2*√s) ≤ C by unfold C; gcongr)
      (mul_le_mul_of_nonneg_left (hb _).2.1 (abs_nonneg _)) (by positivity)
      (by unfold C; positivity)
  · change t/2 < s at hs
    have hp : 0 < s := by linarith
    have d := (h.diff (x+√s*y)).hasDerivAt.comp s
      (((Real.hasDerivAt_sqrt hp.ne').mul_const y).const_add x)
    simpa only [Function.comp_def,H,mul_comm,mul_left_comm,mul_assoc] using d

theorem heat_increment (h : Smooth f) (ht : 0 ≤ t) (x : ℝ) :
    (∫ s in Ioc 0 t, 1/2 * P s (lap f) x) = P t f x - f x := by
  have c := P_time h.lap_bb h.lap_cont x
  have hp := P_time h.bb h.smooth.continuous x
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hp.continuousOn
      (fun _ hs => h.heat_deriv hs.1 x) ((continuous_const.mul c).intervalIntegrable _ _),P_zero]

end StableHeat.SPDE.Smooth
