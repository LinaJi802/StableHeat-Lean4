import StableHeat.Dynkin.Conservation

/-! Continuity estimates for moving tests on the closed time strip. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real Filter Topology MeasureTheory Poisson Heat Grid Dynkin

variable {a s t r T B : ℝ} {f d : Surface} {φ : ℝ → ℝ}

lemma eval_meas (h : BB φ) : Measurable (fun μ : State => eval μ φ) := by
  obtain ⟨B,hB⟩ := h.bound
  have e : (fun μ : State => eval μ φ) = fun μ =>
      eval μ (fun y => φ y + |B|) - eval μ (fun _ => |B|) := by
    ext μ; rw [eval_add μ h (BB.const _),add_sub_cancel_right]
  rw [e]
  exact (eval_meas_nn (h.meas.add measurable_const)
    (fun y => by simp only [Pi.add_apply]; linarith [(abs_le.mp (hB y)).1,le_abs_self B])).sub
      (eval_meas_nn measurable_const (fun _ => abs_nonneg _))

lemma Regular.bb (h : Regular T d) (hr : r ∈ Icc 0 T) : BB (d r) :=
  ⟨(h.space _ hr).measurable,h.bound.choose,h.bound.choose_spec.2 _ hr⟩

lemma Curve.data (h : Curve T f d) (hr : r ∈ Icc 0 T) : Data (f r) :=
  ⟨h.base.bb hr,h.nonneg _ hr⟩

lemma Regular.moving_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → State} (h : Regular T d) (hu : Measurable U) (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    AEStronglyMeasurable (fun w => eval (U w.1) (d w.2)) (clock P s t) := by
  let b := fun r => min (max r 0) T
  have hb (r) : b r ∈ Icc 0 T :=
    ⟨le_min (le_max_right _ _) (hs.trans (hst.trans ht)),min_le_right _ _⟩
  have hm : Measurable (Function.uncurry (fun r ω => eval (U ω) (d (b r)))) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      exact (h.eval_cont (U ω)).comp_continuous (show Continuous b by unfold b; fun_prop) hb
    · exact fun r => (eval_meas (h.bb (hb r))).comp hu
  apply (hm.comp measurable_swap).aestronglyMeasurable.congr
  filter_upwards [clock_time P s t] with w hw
  change eval (U w.1) (d (b w.2)) = _
  simp only [b,max_eq_left (hs.trans hw.1.le),
    min_eq_left (hw.2.trans ht)]

lemma Curve.lipschitz (h : Curve T f d) (hb : ∀ r ∈ Icc 0 T, ∀ x, |d r x| ≤ B)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (μ : State) :
    |eval μ (f t) - eval μ (f s)| ≤ (t-s)*(B*mass μ) := by
  rw [h.evolve s hs t ⟨hst,ht⟩]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ (fun _ => abs_nonneg _))
    (integrableOn_const (C := B*mass μ) (s := Ioc s t) (by finiteness))
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr =>
      bound_eval μ (hb _ (Icc_subset_Icc hs ht (Ioc_subset_Icc_self hr))))).trans_eq ?_)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst]

lemma Curve.cells_limit {q : ℝ → State} (h : Curve T f d) (hc : Cad q) (hs : 0 ≤ s)
    (ht : t ≤ T) (hr : r ∈ Ioc s t) :
    Tendsto (fun n => eval (q (cell n s t r).2) (f (cell n s t r).1)) atTop
      (𝓝 (eval (q r) (f r))) ∧
    Tendsto (fun n => eval (q (cell n s t r).2) (f (cell n s t r).2)) atTop
      (𝓝 (eval (q r) (f r))) := by
  obtain ⟨B,hB,hb⟩ := h.time.bound
  have hc' := right_state hc hr hs
  have rh := Icc_subset_Icc hs ht (Ioc_subset_Icc_self hr)
  have hh := (eval_continuous (h.base.space r rh) ((h.base.bb rh).bound.choose_spec)).tendsto
    (q r) |>.comp hc'
  have h₀ := (mass_cont.tendsto _).comp hc'
  have h₁ := (converges hr).1.mono_right nhdsWithin_le_nhds
  have h₂ := (converges hr).2.mono_right nhdsWithin_le_nhds
  have h₃ := (tendsto_const_nhds (x := r) |>.sub h₁).mul (h₀.const_mul B)
  have h₄ := (h₂.sub_const r).mul (h₀.const_mul B)
  simp only [sub_self,zero_mul,Function.comp_def] at h₃ h₄ hh
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hl := tendsto_iff_dist_tendsto_zero.mp hh
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ _ _).trans
      (add_le_add ?_ le_rfl)) (by simpa only [zero_add] using h₃.add hl)
    rw [dist_comm,Real.dist_eq]
    exact h.lipschitz hb (hs.trans (bounds _ hr).1) (bounds _ hr).2.1 rh.2 _
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hl := tendsto_iff_dist_tendsto_zero.mp hh
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ _ _).trans
      (add_le_add ?_ le_rfl)) (by simpa only [zero_add] using h₄.add hl)
    rw [Real.dist_eq]
    exact h.lipschitz hb rh.1 (bounds _ hr).2.2.1 ((bounds _ hr).2.2.2.1.trans ht) _

end StableHeat.SPDE
