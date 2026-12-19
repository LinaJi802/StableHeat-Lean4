import checks.IntegratedRate

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

def powerPrice (r C D t : ℝ) := C * t^r + D
def powerPrimitive (r C D t : ℝ) := C / (r+1) * |t|^(r+1) + D * |t|

lemma price_rate (hr : -1 < r) (hc : 0 ≤ C) (hd : 0 ≤ D) : Rate (powerPrice r C D) := by
  refine ⟨(measurable_const.mul (measurable_id'.pow_const r)).add measurable_const,?_,?_⟩
  · intro s hs
    exact add_nonneg (mul_nonneg hc (rpow_nonneg hs.le _)) hd
  intro t _
  exact ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) hr).const_mul C).add
    intervalIntegrable_const

lemma price_budget (hr : -1 < r) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    Budget (powerPrimitive r C D) (powerPrice r C D) := by
  have hp : 0 < r + 1 := by linarith
  have h := price_rate hr hc hd
  refine ⟨h,⟨?_,?_,h.int⟩,?_,?_⟩
  · unfold powerPrimitive
    exact (continuous_const.mul (continuous_abs.rpow_const (fun t => Or.inr hp.le))).add
      (continuous_const.mul continuous_abs)
  · intro s hs
    have ha : HasDerivAt (fun x : ℝ => |x|) 1 s := by
      apply (hasDerivAt_id' s).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hs] with x hx
      exact abs_of_pos hx
    apply (((ha.rpow_const (p := r+1) (.inl (abs_pos.mpr hs.ne').ne')).const_mul
      (C / (r+1))).add (ha.const_mul D)).congr_deriv
    rw [abs_of_pos hs,add_sub_cancel_right,powerPrice]
    field_simp
  · simp [powerPrimitive,zero_rpow hp.ne']
  intro t
  unfold powerPrimitive
  positivity

end StableHeat.Mix

#print axioms StableHeat.Mix.price_rate
#print axioms StableHeat.Mix.price_budget

