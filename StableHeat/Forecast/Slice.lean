import StableHeat.Forecast.Bounds

/-! Integrable density slices and L¹ error at every positive time. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

open Clock
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {X : Path Ω}


lemma slice_meas {u : Density Ω} (h : Predictable ℱ u) (t) :
    Measurable (fun p : ℝ × Ω => u t p.2 p.1) :=
  h.meas.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)

def loss (u v : Density Ω) (t : ℝ) (z : ℝ × Ω) := |u t z.2 z.1 - v t z.2 z.1|

lemma loss_budget {P : Measure Ω} [IsProbabilityMeasure P] {u v : Density Ω}
    (hu : Predictable ℱ u) (hv : Predictable ℱ v) (j : ℕ) (ht : 0 < t)
    (he : ∀ᵐ x, Budget P (fun w => |u t w x - v t w x|) (cost μ j t x)) :
    Budget (volume.prod P) (loss u v t) (meter μ j t) :=
  Budget.prod (continuous_abs.measurable.comp ((slice_meas hu t).sub (slice_meas hv t)))
    (ae_of_all _ fun _ => abs_nonneg _)
    ⟨(cost_budget μ j ht).nn,(cost_budget μ j ht).int,le_rfl⟩ he

lemma pair_gap {u v : ℝ → ℝ} (hu : Slice u) (hv : Slice v) (hf : BB f)
    (hb : ∀ x, |f x| ≤ C) :
    |pair u f - pair v f| ≤ C * ∫ x, |u x-v x| := by
  rw [pair,pair,← integral_sub (hu.integral hf) (hv.integral hf),← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hu.integral hf).sub
    (hv.integral hf)).abs ((hu.int.sub hv.int).abs.const_mul C) (fun x => ?_))
  simp only [← sub_mul,abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)

namespace Run
variable (R : Run a μ d)

lemma u_slice (ht : 0 < t) :
    Budget (volume.prod (dist a)) (fun p => R.u t p.2 p.1) (mass μ) :=
  Budget.prod (slice_meas R.pred_u t) (ae_of_all _ fun _ => R.u_nn _ _ _)
    (M_budget μ ht) ((R.ae_observed ht).mono fun _ hx => R.budget_u hx)

lemma slices (ht : 0 < t) : ∀ᵐ w ∂dist a, Slice (R.u t w) := by
  filter_upwards [(R.u_slice ht).int.prod_left_ae] with w hw
  exact ⟨R.pred_u.space _ _,R.u_nn _ _,hw⟩

lemma approx_loss (j n) (ht : 0 < t) :
    Budget (volume.prod (base a)) (loss (Cut.density a (d n) μ) (R.approx j n) t)
      (meter μ j t) :=
  loss_budget (Cut.predictable _ _ _) (R.pred_approx j n) j ht
    ((R.ae_observed ht).mono fun _ hx => R.cost_approx j n hx)

lemma view_loss (j) (ht : 0 < t) :
    Budget (volume.prod (dist a)) (loss R.u (R.view j) t) (meter μ j t) :=
  loss_budget R.pred_u (R.pred_view j) j ht
    ((R.ae_observed ht).mono fun _ hx => R.cost_view j hx)

lemma view_slice (j) (ht : 0 < t) (w) : Slice (R.view j t w) := by
  have he : R.view j t w = fun x => M (t-Clock.past R.ha μ j t) x
      (R.X (Clock.past R.ha μ j t) w) := funext (forecast_eq R.ha μ j R.X ht w)
  rw [he]
  exact (Physical.state_slice (sub_pos.mpr (scheduled R.ha μ j ht).1) _).1

lemma view_pair (j) (ht : 0 < t) (w) (hf : BB f) :
    pair (R.view j t w) f =
      eval (R.X (Clock.past R.ha μ j t) w) (P (t-Clock.past R.ha μ j t) f) := by
  rw [← Physical.state_dual _ (sub_pos.mpr (scheduled R.ha μ j ht).1) hf]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only [view]
    rw [forecast_eq _ _ _ _ ht,mul_comm])

lemma view_gap (j) (ht : 0 < t) (hf : BB f) (hb : ∀ x, |f x| ≤ C) :
    Budget (dist a) (fun w => |pair (R.u t w) f - pair (R.view j t w) f|) (C * meter μ j t) := by
  have hc := (abs_nonneg _).trans (hb 0)
  have hm {v : Density Space} (hv : Predictable (stages a) v) :
      Measurable (fun w => pair (v t w) f) :=
    param_integral (((slice_meas hv t).comp measurable_swap).mul (hf.meas.comp measurable_snd))
  refine ((R.view_loss j ht).integrate.scale hc).mono
    (continuous_abs.measurable.comp ((hm R.pred_u).sub (hm (R.pred_view j))))
    (ae_of_all _ fun _ => abs_nonneg _) ?_
  exact (R.slices ht).mono fun w hw => pair_gap hw (R.view_slice j ht w) hf hb

end Run
end StableHeat.Joint
