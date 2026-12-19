import StableHeat.Solution

/-! Pairing finite measures with tests and boundedness along càdlàg paths. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology

variable {φ ψ : ℝ → ℝ} {B s t : ℝ}

lemma eval_nn (μ : State) (hp : ∀ y, 0 ≤ φ y) : 0 ≤ eval μ φ :=
  integral_nonneg hp

lemma bound_eval (μ : State) (h : ∀ y, |φ y| ≤ B) :
    |eval μ φ| ≤ B * mass μ := by
  unfold eval
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he := integral_mono_of_nonneg (ae_of_all (μ : Measure ℝ) (fun y => norm_nonneg (φ y)))
    (integrable_const B) (ae_of_all _ fun y => show ‖φ y‖ ≤ B by rw [Real.norm_eq_abs]; exact h y)
  simpa [integral_const,smul_eq_mul,measureReal_def,← FiniteMeasure.ennreal_mass,mass,mul_comm] using he

lemma eval_continuous (hc : Continuous φ) (hb : ∀ x, |φ x| ≤ B) :
    Continuous (fun μ => eval μ φ) := by
  let f := BoundedContinuousFunction.mkOfBound ⟨φ,hc⟩ (B+B) fun x y => by
    change dist (φ x) (φ y) ≤ B+B
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  exact FiniteMeasure.continuous_integral f

lemma Test.lap_continuous (h : Test φ) : Continuous (lap φ) :=
  (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp h.1).2).2.continuous

lemma Test.lap_bound (h : Test φ) : ∃ C ≥ 0, ∀ x, |lap φ x| ≤ C := by
  obtain ⟨C,hC⟩ := h.2.deriv.deriv.exists_bound_of_continuous h.lap_continuous
  exact ⟨C,(norm_nonneg _).trans (hC 0),fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩

lemma Test.meas (h : Test φ) : Measurable φ := h.1.continuous.measurable

lemma Test.eval_cont (h : Test φ) : Continuous (fun μ => eval μ φ) := by
  obtain ⟨C,hC⟩ := h.2.exists_bound_of_continuous h.1.continuous
  exact eval_continuous (B := C) h.1.continuous fun x => by rw [← Real.norm_eq_abs]; exact hC x

lemma Test.eval_lap_cont (h : Test φ) : Continuous (fun μ => eval μ (lap φ)) :=
  eval_continuous h.lap_continuous h.lap_bound.choose_spec.2

variable {Ω : Type*} {X : Path Ω} {ω : Ω}

lemma along {f : State → ℝ} (hc : Continuous f)
    (h : IsCadlag (fun t => X (max t 0) ω)) (hs : 0 ≤ s) (t) :
    IntegrableOn (fun r => f (X r ω)) (Ioc s t) := by
  have hd := h.continuous_comp hc
  obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hd
    (isCompact_Icc (a := s) (b := t))).exists_norm_le
  refine (IntegrableOn.of_bound (isCompact_Icc.measure_lt_top (μ := volume))
    hd.isRightContinuous.measurable.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => hC _ ⟨x,hx,rfl⟩))).mono_set
      (Ioc_subset_Icc_self (a := s) (b := t)) |>.congr_fun ?_ measurableSet_Ioc
  intro r hr
  simp only [Function.comp_apply,max_eq_left (hs.trans hr.1.le)]

lemma along_mass (h : IsCadlag (fun t => X (max t 0) ω)) (hs : 0 ≤ s) (t) :
    IntegrableOn (fun r => mass (X r ω)) (Ioc s t) :=
  along mass_cont h hs t

lemma control_part (h : IsCadlag (fun t => X (max t 0) ω)) (hs : 0 ≤ s) {T : ℝ}
    (ht : t ≤ T) : (∫ r in Ioc s t, mass (X r ω)) ≤ ∫ r in Ioc 0 T, mass (X r ω) :=
  setIntegral_mono_set (along_mass h le_rfl T) (ae_of_all _ fun _ => mass_nn _)
    (ae_of_all _ fun _ hr => Ioc_subset_Ioc hs ht hr)

lemma drift_bound (hc : IsCadlag (fun t => X (max t 0) ω)) (h : Test φ)
    (hs : 0 ≤ s) (t) (hd : ∀ x, |lap φ x| ≤ B) :
    |drift X φ ω s t| ≤ B * ∫ r in Ioc s t, mass (X r ω) := by
  have hi := along h.eval_lap_cont hc hs t
  have hj := along_mass hc hs t
  have hm := integral_mono hi.abs (hj.const_mul B) (fun r => bound_eval (X r ω) hd)
  rw [integral_const_mul] at hm
  rw [drift,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((abs_integral_le_integral_abs).trans hm)

end StableHeat.SPDE
