import checks.DriftMajorant

noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Heat Bands Jump
open scoped ENNReal NNReal
variable (q : Tune) {a τ T s t h ε : ℝ} {f g : ℝ → ℝ}

open Jet
variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Sample Bool Ω W Z}

/-- The nonzero-drift version of the jet argument. Only the drift
at zero total mass is required to vanish. -/
structure WithDrift (S : Sample Bool Ω W Z) : Prop where
  valid : S.Valid
  empty : ∀ᵐ w ∂S.time, total (S.state w) = 0 → S.drift w = 0
  lo : Integrable (fun ω => total (S.left ω)) S.P
  hi : Integrable (fun ω => total (S.right ω)) S.P
  analytic : ∀ F, Generated F → S.Law F

lemma shifted_law_drift (h : WithDrift S) (he : 0 < ε) : S.Law (shifted q ε) := by
  have ht := bounded_lim q he
  refine Sample.Law.pass (p := fun n => bounded q (mesh n) ε)
    (fun n => h.analytic _ (bounded_gen q (mesh_pos n) he)) h.lo h.hi
    (h.valid.driftInt.const_mul 4) (h.valid.jumpInt.const_mul (remConst q ε))
    (fun n => h.valid.left.mono fun _ hx => bounded_val q (mesh_pos n) he.le hx)
    (fun n => h.valid.right.mono fun _ hx => bounded_val q (mesh_pos n) he.le hx)
    (fun n => ?_) (fun n => ?_)
    (h.valid.left.mono fun _ hx => ht.value _ hx) (h.valid.right.mono fun _ hx => ht.value _ hx)
    (h.valid.state.mono fun _ hx => ht.deriv _ hx _) ?_
  · exact h.valid.state.mono fun _ hx => bounded_dir_bound q (mesh_pos n) he.le hx _
  · filter_upwards [h.valid.pre,h.valid.jump] with z hx hv
    exact bounded_rem_hessian q (mesh_small n) he hx hv
  · filter_upwards [h.valid.pre,h.valid.jump] with z hx hv
    exact ht.remainder hx hv

theorem remove_drift (h : WithDrift S)
    (hi : Integrable (fun z => major q (S.pre z) (S.jump z)) S.marks)
    (h₀ : ∀ᵐ z ∂S.marks, total (S.pre z) = 0 → total (S.jump z) = 0) :
    S.Law (shifted q 0) := by
  refine Sample.Law.pass (p := fun n => shifted q (mesh n)) (fun n => shifted_law_drift q h (mesh_pos n))
    h.lo h.hi (h.valid.driftInt.const_mul 4) (hi.const_mul 5)
    (fun n => h.valid.left.mono fun _ hx => shifted_bound q (mesh_pos n).le hx)
    (fun n => h.valid.right.mono fun _ hx => shifted_bound q (mesh_pos n).le hx)
    (fun n => ?_) (fun n => ?_)
    (h.valid.left.mono fun _ hx => shifted_lim q hx) (h.valid.right.mono fun _ hx => shifted_lim q hx)
    ?_ ?_
  · exact h.valid.state.mono fun _ hx => shifted_dir_bound q (mesh_pos n).le hx _
  · filter_upwards [h.valid.pre,h.valid.jump,h₀] with z hx hv hz
    exact major_bound_hessian q hx hv (mesh_pos n).le hz
  · filter_upwards [h.valid.state,h.empty] with w hx hz
    exact shifted_dir_limit q hx hz
  · filter_upwards [h.valid.pre,h.valid.jump,h₀] with z hx hv hz
    exact shifted_rlim q hx hv hz

end StableHeat.Physical

#print axioms StableHeat.Physical.shifted_law_drift
#print axioms StableHeat.Physical.remove_drift

