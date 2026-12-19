import checks.OffsetDerivative

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}

open Manuscript.Details
variable {b d x : ℝ}

omit m in
lemma offset_slope (X Y : Path Ω) (s) (hh : 0 < h) (ht : h < t) (he : 0 ≤ ε) (x w) :
    DCap (fun r => offset q ε X Y s r x w) t
      (2*speed h*(mass (X s w)+mass (Y s w))) := by
  apply DCap.of_deriv (offset_deriv q X Y s (hh.trans ht) he x w)
  have hb := (smoothed_state hh ht x (X s w)).2
  have hc := (smoothed_state hh ht x (Y s w)).2
  rw [Real.norm_eq_abs] at hb hc
  simp only [Real.norm_eq_abs,shifted_dir,probe,slopePair,Bool.false_eq_true,ite_false,ite_true]
  apply (q.grad_le _ _ _ (add_nonneg (amount_nn X Y s (hh.trans ht) x w) he)).trans
  rw [mul_assoc,mul_add (speed h),two_mul]
  exact add_le_add ((abs_sub _ _).trans (add_le_add hb hc))
    ((abs_add_le _ _).trans (add_le_add hb hc))

lemma offset_cost (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : 0 < h) (ht : h ≤ t) (he : 0 ≤ ε) (x) :
    Budget P (fun w => |offset q ε X Y s t x w|) (Form.Z/√h*(2*mass μ)) := by
  have hb := (mass_pair hx hy hs).scale (div_nonneg Form.Z_pos.le (sqrt_nonneg h))
  refine hb.mono (moffset q hx hy hs ε measurable_const measurable_const measurable_id').norm
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun w => ?_)
  dsimp only
  rw [mul_add]
  exact (offset_bound q X Y s (hh.trans_le ht) he x w).trans (add_le_add
    ((le_abs_self _).trans (bound_eval _ (heat_cap hh ht _)))
    ((le_abs_self _).trans (bound_eval _ (heat_cap hh ht _))))

end StableHeat.Physical

#print axioms StableHeat.Physical.offset_slope
#print axioms StableHeat.Physical.offset_cost

