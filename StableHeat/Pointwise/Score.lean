import StableHeat.Pointwise.Rate

/-! Continuity of endpoint scores without any density assumption at a specified time. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE Bands Jump
open SPDE.Dynkin (root root_nonneg totals totals_int)
variable (q : Tune) {a b x y h r s t τ T C : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ} {X Y : Path Ω}
  {u v : Density Ω} {μ : State}


omit m in
lemma endpoint_control (X Y : Path Ω) (s x w) (hh : 0 < h) :
    ControlledAt h (fun r => endpoint q X Y s r x w)
      (Form.Z/√(h/2)*(mass (X s w)+mass (Y s w))) := by
  have h₁ := Cut.M_time (X s w) hh x
  have h₂ := Cut.M_time (Y s w) hh x
  refine ⟨q.φ_lim (h₁.sub h₂) (h₁.add h₂)
      (add_nonneg (M_nn hh _ _) (M_nn hh _ _)),fun r hr => ?_⟩
  have hp := half_pos hh
  rw [abs_of_nonneg (endpoint_nn _ _ _ _ _ _ _),mul_add]
  exact (endpoint_le q X Y s (hp.trans_le hr.1) x w).trans (add_le_add
    ((le_abs_self _).trans (bound_eval _ (heat_cap hp hr.1 _)))
    ((le_abs_self _).trans (bound_eval _ (heat_cap hp hr.1 _))))

lemma reward_control (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : 0 ≤ s) (hh : h ∈ Ioo (0:ℝ) 1) (x) :
    ControlledAt h (fun r => reward q P X Y s r x) (Form.Z/√(h/2)*(2*mass μ)) :=
  average_control (F := fun r => endpoint q X Y s r x) hh
    (fun _ => mendpoint q hx hy hs measurable_const measurable_const measurable_id')
    (ae_of_all _ fun w => endpoint_control q X Y s x w hh.1)
    ((mass_pair hx hy hs).scale (div_nonneg Form.Z_pos.le (sqrt_nonneg _)))

lemma score_time_continuous (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (hs : s ∈ Icc (0:ℝ) T) (hh : h ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (score q T P X Y s) h :=
  (constant_control (m := spatialWeight)
    (F := fun r x => ratio T (s+r) x * reward q P X Y s r x) hh
    (fun _ => (mratio T measurable_const measurable_id').mul
      (mreward q hx hy hs.1 measurable_const measurable_id'))
    (ae_of_all _ fun x => (ratio_control hs hh.1 x).mul (reward_control q hx hy hs.1 hh x))
    (mul_nonneg (unitCap_pos T).le (mul_nonneg (div_nonneg Form.Z_pos.le (sqrt_nonneg _))
      (mass_pair hx hy hs.1).pos))).cont

end StableHeat.Physical

