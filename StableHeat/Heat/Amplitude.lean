import StableHeat.Heat.Stein

/-! Time factors in a transported equation. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology
variable {u F : SpaceTime} {b d : ℝ → ℝ} {s t : ℝ}

lemma bound_on {f : ℝ → ℝ} (h : ContinuousOn f (Icc s t)) :
    ∃ C ≥ 0, ∀ r ∈ Icc s t, |f r| ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨max C 0, le_max_right _ _, fun r hr =>
    (show |f r| ≤ C by simpa only [Real.norm_eq_abs] using hC r hr).trans (le_max_left _ _)⟩

structure Amplitude (b d : ℝ → ℝ) : Prop where
  diff : ∀ t > 0, HasDerivAt b (d t) t
  cont : ∀ t > 0, ContinuousAt d t

lemma Amplitude.cont_b (h : Amplitude b d) {r : ℝ} (hr : 0 < r) : ContinuousAt b r :=
  (h.diff r hr).continuousAt

lemma Amplitude.ac (h : Amplitude b d) (hs : 0 < s) (hst : s ≤ t) :
    AbsolutelyContinuousOnInterval b s t := by
  obtain ⟨C,_,hc⟩ := bound_on (s := s) (t := t) (f := d)
    (fun _ hr => (h.cont _ (hs.trans_le hr.1)).continuousWithinAt)
  exact ac_of_bounded_derivative hst (fun _ hr =>
    (h.cont_b (hs.trans_le hr.1)).continuousWithinAt)
    (fun _ hr => h.diff _ (hs.trans hr.1)) (fun _ hr => hc _ (Ioo_subset_Icc_self hr))

lemma Trajectory.multiply (h : Trajectory u F) (hb : Amplitude b d) :
    Trajectory (fun r y => b r * u r y)
      (fun r y => d r * u r y + b r * F r y) := by
  refine ⟨⟨fun _ hr => (h.bb _ hr).scale _,?_⟩,
    fun _ hr => ((h.bb _ hr).scale _).add ((h.source _ hr).scale _),?_,?_⟩
  · intro s T hs hst
    obtain ⟨C,hC,hc⟩ := h.bound s T hs hst
    obtain ⟨B,hB,hB'⟩ := bound_on (f := b) (s := s) (t := T)
      (fun _ hr => (hb.cont_b (hs.trans_le hr.1)).continuousWithinAt)
    refine ⟨B*C,mul_nonneg hB hC,fun r hr x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hB' _ hr) (hc _ hr x) (abs_nonneg _) hB
  · intro s t hs hst x
    apply ((hb.ac hs hst).fun_mul (h.ac hs hst x)).congr
    exact fun _ _ => (P_scale _ _ _ _).symm
  · intro s t hs hst x
    filter_upwards [h.diff hs hst x,ae_restrict_mem measurableSet_Ioo] with r hr hm
    have hp := hs.trans hm.1
    apply (((hb.diff _ hp).mul hr).congr_of_eventuallyEq ?_).congr_deriv
    · rw [back,back,back,P_add ((h.bb _ hp).scale _) ((h.source _ hp).scale _),P_scale,P_scale]
    · exact .of_forall fun z => P_scale _ _ _ _

lemma power_amplitude (B k : ℝ) :
    Amplitude (fun t => B*t^k) (fun t => (B*t^k) * (k/t)) := by
  constructor
  · intro t ht
    apply (((hasDerivAt_id' t).rpow_const (p := k) (.inl ht.ne')).const_mul B).congr_deriv
    simp only [rpow_sub ht, rpow_one]
    ring
  · intro t ht
    have hn := ht.ne'
    exact (continuousAt_const.mul ((continuousAt_id' t).rpow_const (.inl hn))).mul
      (continuousAt_const.div (continuousAt_id' t) hn)

lemma boosted_amplitude (B k C r : ℝ) :
    Amplitude (fun t => B*t^k*exp (C*(1-t^(-r)))) (fun t =>
      (B*t^k*exp (C*(1-t^(-r)))) * (k/t + C*r*t^(-r-1))) := by
  constructor
  · intro t ht
    have e := (((hasDerivAt_id' t).rpow_const (p := -r) (.inl ht.ne')).const_sub 1).const_mul C
    apply (((power_amplitude B k).diff _ ht).mul e.exp).congr_deriv
    ring
  · intro t ht
    have hn := ht.ne'
    have hp (d : ℝ) : ContinuousAt (fun x => x^d) t := (continuousAt_id' t).rpow_const (.inl hn)
    have h₁ : ContinuousAt (fun x => B*x^k) t := continuousAt_const.mul (hp k)
    have h₂ : ContinuousAt (fun x => exp (C*(1-x^(-r)))) t :=
      Real.continuous_exp.continuousAt.comp (f := fun x => C*(1-x^(-r)))
        (continuousAt_const.mul (continuousAt_const.sub (hp (-r))))
    have h₃ : ContinuousAt (fun x => k/x + C*r*x^(-r-1)) t :=
      (continuousAt_const.div (continuousAt_id' t) hn).add (continuousAt_const.mul (hp _))
    exact (h₁.mul h₂).mul h₃

end StableHeat.Heat
