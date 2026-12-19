import StableHeat.Forecast.Slice

/-! Each recovered slice represents the state, including at every fixed positive time. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}

namespace Run
variable (R : Run a μ d)
include R

open Clock
variable {x : ℝ} {j : ℕ}


lemma eval_gap (ht : 0 < t) (hf : BB f) (hc : Continuous f)
    (hC : ∀ x, |f x| ≤ C) (j : ℕ) (he : 0 < ε) :
    Budget (dist a) (fun w => |eval (R.X t w) f - pair (R.u t w) f|)
      (Cut.allowance ε ((t-Clock.past R.ha μ j t)*(C^a*mass μ)) + C * meter μ j t) := by
  have hs := past_nn R.ha μ j t
  have hst := (scheduled R.ha μ j ht).1.le
  have hi := (R.error hs hst hf hc hC he).add (R.view_gap j ht hf hC)
  have hm : Measurable (fun w => pair (R.u t w) f) :=
    param_integral (((slice_meas R.pred_u t).comp measurable_swap).mul (hf.meas.comp measurable_snd))
  refine hi.mono (continuous_abs.measurable.comp (((eval_meas hf).comp (R.meas ht.le)).sub hm))
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun w => ?_)
  dsimp only
  rw [R.view_pair j ht w hf,abs_sub_comm (pair _ _)]
  exact abs_sub_le _ _ _

lemma eval_u (ht : 0 < t) (hf : BB f) (hc : Continuous f) :
    ∀ᵐ w ∂dist a, eval (R.X t w) f = pair (R.u t w) f := by
  obtain ⟨C,hC⟩ := hf.bound
  have hh := R.eval_gap ht hf hc hC 0 one_pos
  have hz : (∫ w, |eval (R.X t w) f - pair (R.u t w) f| ∂dist a) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (integral_nonneg_of_ae hh.nn)
    have hu := ((past_time R.ha μ ht).const_sub t).mul_const (C^a*mass μ)
    rw [sub_self,zero_mul] at hu
    have hl := (meter_zero μ ht).const_mul C
    rw [mul_zero] at hl
    obtain ⟨j,hj,hj'⟩ := ((allowance_small hu (half_pos he)).and
      (hl.eventually (ge_mem_nhds (half_pos he)))).exists
    rw [zero_add]
    exact (R.eval_gap ht hf hc hC j (div_pos (half_pos he) (by norm_num : (0:ℝ)<8))).le.trans
      ((add_le_add hj hj').trans_eq (add_halves ε))
  exact ((integral_eq_zero_iff_of_nonneg_ae hh.nn hh.int).mp hz).mono fun _ h =>
    sub_eq_zero.mp (abs_eq_zero.mp h)

lemma represents_at (ht : 0 < t) :
    ∀ᵐ w ∂dist a, Represents (R.X t w) (R.u t w) := by
  have hh (n : ℕ) (q : ℚ) := R.eval_u ht (heatTest_data (mesh_pos n) q).toBB (heat_cont _ _)
  filter_upwards [R.slices ht,ae_all_iff.mpr fun n => ae_all_iff.mpr (hh n)] with w hw he
  let m := volume.withDensity (fun x => ENNReal.ofReal (R.u t w x))
  have hm : IsFiniteMeasure m := by
    refine ⟨?_⟩
    rw [show m = _ from rfl,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw.int (ae_of_all _ hw.nn)]
    exact ENNReal.ofReal_lt_top
  let ν : State := ⟨m,hm⟩
  have hr : Represents ν (R.u t w) := ⟨hw.meas,hw.nn,rfl⟩
  have hu : R.X t w = ν := identify fun n q => (he n q).trans (hr.eval _).symm
  rw [hu]
  exact hr

end Run
end StableHeat.Joint
