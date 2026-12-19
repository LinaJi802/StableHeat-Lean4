import checks.JumpByHessian
import StableHeat.Physical.Cost
import StableHeat.Physical.Convergence
import StableHeat.Physical.Removal

/-! Transfer the segment bound through both cutoffs of the jet law. -/
noncomputable section

namespace StableHeat
open Real Set Filter Topology MeasureTheory SPDE Jet Jump
namespace Physical
variable (q : Tune) {b j r d ε : ℝ} {F G : Test Bool} {v x : Vec Bool}

lemma bounded_rem_hessian (hd : d ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    |(bounded q d ε).rem x v| ≤ remConst q ε*Jet.cost ‖v‖ := by
  let F := cutoff d false
  let G := cutoff d true
  have hw : ε ≤ F.val x+G.val x+ε := le_add_of_nonneg_left
    (add_nonneg (cut_bounds hd.1 hx _).1 (cut_bounds hd.1 hx _).1)
  have hF := cut_step hd.1 hx hv false
  have hG := cut_step hd.1 hx hv true
  have ht := q.rem_cost_hessian (F.val x-G.val x) (he.le.trans hw) (q.σ_pos he)
    (q.σ_mono he.le hw) (sub_sum hF.1 hG.1)
  have hc := cost_norm (q.σ_pos he) (add_nonneg hF.1 hG.1) (norm_nonneg v)
    (by rw [two_mul]; exact add_le_add hF.2 hG.2)
  have hg := q.grad_le (F.val x-G.val x) (F.rem x v-G.rem x v)
    (F.rem x v+G.rem x v) (he.le.trans hw)
  have hs : |F.rem x v|+|G.rem x v| ≤ Jet.cost ‖v‖+Jet.cost ‖v‖ :=
    add_le_add (cut_rem hd hx hv _) (cut_rem hd hx hv _)
  rw [bounded,composed_rem,remConst]
  refine (abs_add_le _ _).trans ?_
  unfold F G at *
  linarith only [ht,hc,hg,(abs_sub _ _).trans hs,(abs_add_le _ _).trans hs]

end Physical
end StableHeat

namespace StableHeat
open Real Set Filter Topology MeasureTheory SPDE Jet Jump

namespace Physical
variable (q : Tune) {ε : ℝ}

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Sample Bool Ω W Z}

lemma shifted_law_hessian (h : Aligned S) (he : 0 < ε) : S.Law (shifted q ε) := by
  have ht := bounded_lim q he
  refine Sample.Law.pass (p := fun n => bounded q (mesh n) ε)
    (fun n => h.analytic _ (bounded_gen q (mesh_pos n) he)) h.lo h.hi
    (integrable_zero W ℝ S.time) (h.valid.jumpInt.const_mul (remConst q ε))
    (fun n => h.valid.left.mono fun _ hx => bounded_val q (mesh_pos n) he.le hx)
    (fun n => h.valid.right.mono fun _ hx => bounded_val q (mesh_pos n) he.le hx)
    (fun n => ?_) (fun n => ?_)
    (h.valid.left.mono fun _ hx => ht.value _ hx) (h.valid.right.mono fun _ hx => ht.value _ hx)
    (h.valid.state.mono fun _ hx => ht.deriv _ hx _) ?_
  · filter_upwards [h.drift] with w hw
    simp [hw,bounded,diff_dir,cutoff,coordinate,Tune.grad]
  · filter_upwards [h.valid.pre,h.valid.jump] with z hx hv
    exact bounded_rem_hessian q (mesh_small n) he hx hv
  · filter_upwards [h.valid.pre,h.valid.jump] with z hx hv
    exact ht.remainder hx hv

end Physical
end StableHeat

namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Jump Jet
variable (q : Tune) {ε : ℝ} {x v : Vec Bool}

lemma major_bound_hessian (hx : 0 ≤ x) (hv : 0 ≤ v) (he : 0 ≤ ε) (h₀ : total x = 0 → total v = 0) :
    |(shifted q ε).rem x v| ≤ 5*major q x v := by
  rw [shifted_rem]
  rcases (total_nn hx).eq_or_lt with h|h
  · have hh := total_zero hv (h₀ h.symm)
    simp [hh,major,total,Jump.cost]
  · exact q.rem_cost_hessian _ (add_nonneg h.le he) (q.σ_pos h)
      (q.σ_mono h.le (le_add_of_nonneg_right he)) (signed_le hv)

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Sample Bool Ω W Z}

theorem remove_hessian (h : Aligned S)
    (hi : Integrable (fun z => major q (S.pre z) (S.jump z)) S.marks)
    (h₀ : ∀ᵐ z ∂S.marks, total (S.pre z) = 0 → total (S.jump z) = 0) :
    S.Law (shifted q 0) := by
  refine Sample.Law.pass (p := fun n => shifted q (mesh n)) (fun n => shifted_law_hessian q h (mesh_pos n))
    h.lo h.hi (integrable_zero W ℝ S.time) (hi.const_mul 5)
    (fun n => h.valid.left.mono fun _ hx => shifted_bound q (mesh_pos n).le hx)
    (fun n => h.valid.right.mono fun _ hx => shifted_bound q (mesh_pos n).le hx)
    (fun n => ?_) (fun n => ?_)
    (h.valid.left.mono fun _ hx => shifted_lim q hx) (h.valid.right.mono fun _ hx => shifted_lim q hx)
    ?_ ?_
  · filter_upwards [h.drift] with w hw
    simp [hw,shifted_dir,Tune.grad]
  · filter_upwards [h.valid.pre,h.valid.jump,h₀] with z hx hv hz
    exact major_bound_hessian q hx hv (mesh_pos n).le hz
  · filter_upwards [h.drift] with w hw
    simp [hw,shifted_dir,Tune.grad]
  · filter_upwards [h.valid.pre,h.valid.jump,h₀] with z hx hv hz
    exact shifted_rlim q hx hv hz

end StableHeat.Physical

#print axioms StableHeat.Physical.bounded_rem_hessian
#print axioms StableHeat.Physical.shifted_law_hessian
#print axioms StableHeat.Physical.major_bound_hessian
#print axioms StableHeat.Physical.remove_hessian

