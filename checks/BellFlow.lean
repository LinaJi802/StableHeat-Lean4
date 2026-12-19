import checks.ScaledField

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {h x y z : ℝ} {φ ψ : ℝ → ℝ}


lemma bell_op_data (a : ℝ) :
    Continuous (Sampling.move a bell) ∧ BB (Sampling.move a bell) := by
  have hh : Sampling.move a bell = fun x => (p a-1/4-x^2/8)*bell x := by
    ext y
    simpa using bell_move a 1 y
  constructor
  · rw [hh]; unfold bell; fun_prop
  simpa using bell_move_bb a 1

lemma bell_image_cont (hh : 0 < h) (ht : 0 ≤ t) (a x y) :
    ContinuousOn (bellImage a h t x y) (Icc 0 t) := by
  intro s hs
  have hp := add_pos_of_pos_of_nonneg hh hs.1
  have hu : 0 < t+2*h+s := by linarith [hs.1]
  apply ContinuousAt.continuousWithinAt
  apply ((bell_weight_deriv hp a).continuousAt.comp (f := fun v => h+v) (by fun_prop)).mul
  have hc : ContinuousAt (fun v => t+2*h+v) s := by fun_prop
  refine (continuousAt_const.div hc.sqrt (sqrt_pos_of_pos hu).ne').mul ?_
  apply Real.continuous_exp.continuousAt.comp
  exact continuousAt_const.div (continuousAt_const.mul hc) (mul_pos (by norm_num : (0:ℝ)<2) hu).ne'

theorem bell_flow (ha : 1 < a) (hh : 0 < h) (x : ℝ) :
    Flow (forward a h x bell) (forwardOp a h x bell) := by
  have hf := forward_field ha hh x bell_smooth.smooth.continuous bell_data.toBB
  have hd := op_field ha hh x (bell_op_data a).1 (bell_op_data a).2
  refine ⟨hf,hd,fun r => (zoom_data bell_data (by
    exact add_pos_of_pos_of_nonneg hh (le_max_right r 0)) a x).nn,?_⟩
  intro t ht y
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hd.back_int t y)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (bell_image_cont hh ht a x y) (f' := fun s => -back (forwardOp a h x bell) t y s)
    (fun s hs => by
      rw [back,forwardOp,max_eq_left hs.1.le]
      exact bell_image_deriv (add_pos hh hs.1) hs.2 _ _ _) hi.neg
  rw [intervalIntegral.integral_neg,← J_eq _ _ ht,bell_image
    (add_pos_of_pos_of_nonneg hh ht) le_rfl,bell_image (by simpa using hh : 0 < h+0) ht,
    sub_self,P_zero,sub_zero] at he
  rw [forward,max_eq_left ht,forward,max_self]
  linarith

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.bell_op_data
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_image_cont
#print axioms StableHeat.Growth.Sampling.Quadratic.bell_flow

