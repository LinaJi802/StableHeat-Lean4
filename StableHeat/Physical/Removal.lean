import StableHeat.Physical.Convergence

/-! Removal of the positive offset. At zero total mass there is no
jump for almost every mark. No gradient limit at the origin is needed. -/
noncomputable section
namespace StableHeat.Physical
open Real Set Filter Topology MeasureTheory SPDE Jump Jet
variable (q : Tune) {ε : ℝ} {x v : Vec Bool}

def major (x v : Vec Bool) : ℝ := Jump.cost (q.σ (total x)) (total v)

lemma major_bound (hx : 0 ≤ x) (hv : 0 ≤ v) (he : 0 ≤ ε) (h₀ : total x = 0 → total v = 0) :
    |(shifted q ε).rem x v| ≤ 5*major q x v := by
  rw [shifted_rem]
  rcases (total_nn hx).eq_or_lt with h|h
  · have hh := total_zero hv (h₀ h.symm)
    simp [hh,major,total,Jump.cost]
  · exact q.rem_cost _ (add_nonneg h.le he) (q.σ_pos h)
      (q.σ_mono h.le (le_add_of_nonneg_right he)) (signed_le hv)

lemma shifted_lim (hx : 0 ≤ x) :
    Tendsto (fun n => (shifted q (mesh n)).val x) atTop (𝓝 ((shifted q 0).val x)) := by
  simp only [shifted_val,add_zero]
  have ht := (tendsto_nhdsWithin_iff.mp mesh_limit).1.const_add (total x)
  rw [add_zero] at ht
  exact q.φ_lim tendsto_const_nhds ht (total_nn hx)

lemma shifted_rlim (hx : 0 ≤ x) (hv : 0 ≤ v) (h₀ : total x = 0 → total v = 0) :
    Tendsto (fun n => (shifted q (mesh n)).rem x v) atTop (𝓝 ((shifted q 0).rem x v)) := by
  rcases (total_nn hx).eq_or_lt with h|h
  · simp [total_zero hv (h₀ h.symm),shifted_rem]
  · have ht := (tendsto_nhdsWithin_iff.mp mesh_limit).1.const_add (total x)
    rw [add_zero] at ht
    have hd : Tendsto (fun n => (shifted q (mesh n)).dir x v) atTop
        (𝓝 ((shifted q 0).dir x v)) := by
      simp only [shifted_dir,add_zero]
      exact q.grad_lim tendsto_const_nhds ht tendsto_const_nhds tendsto_const_nhds h
    exact ((shifted_lim q (add_nonneg hx hv)).sub (shifted_lim q hx)).sub hd

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Sample Bool Ω W Z}

theorem remove (h : Aligned S)
    (hi : Integrable (fun z => major q (S.pre z) (S.jump z)) S.marks)
    (h₀ : ∀ᵐ z ∂S.marks, total (S.pre z) = 0 → total (S.jump z) = 0) :
    S.Law (shifted q 0) := by
  refine Sample.Law.pass (p := fun n => shifted q (mesh n)) (fun n => shifted_law q h (mesh_pos n))
    h.lo h.hi (integrable_zero W ℝ S.time) (hi.const_mul 5)
    (fun n => h.valid.left.mono fun _ hx => shifted_bound q (mesh_pos n).le hx)
    (fun n => h.valid.right.mono fun _ hx => shifted_bound q (mesh_pos n).le hx)
    (fun n => ?_) (fun n => ?_)
    (h.valid.left.mono fun _ hx => shifted_lim q hx) (h.valid.right.mono fun _ hx => shifted_lim q hx)
    ?_ ?_
  · filter_upwards [h.drift] with w hw
    simp [hw,shifted_dir,Tune.grad]
  · filter_upwards [h.valid.pre,h.valid.jump,h₀] with z hx hv hz
    exact major_bound q hx hv (mesh_pos n).le hz
  · filter_upwards [h.drift] with w hw
    simp [hw,shifted_dir,Tune.grad]
  · filter_upwards [h.valid.pre,h.valid.jump,h₀] with z hx hv hz
    exact shifted_rlim q hx hv hz

end StableHeat.Physical
