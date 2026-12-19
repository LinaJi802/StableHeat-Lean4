import checks.GaussianOperator

/-! The concrete Gaussian propagator. First use positivity to obtain
‖U-U₀‖ ≤ exp(I)-1 for two-sided integrated killing cost I. Then use the
exact unperturbed projection estimate, with no eigenfunction constants. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

def groundVector (Q : Frame a) : GaussianSpace := Q.G.unit_mem.f_mem.toLp _

lemma ground_ae (Q : Frame a) : ⇑(groundVector Q) =ᵐ[m] Q.G.unit :=
  Q.G.unit_mem.f_mem.coeFn_toLp

def projector (Q : Frame a) : GaussianSpace →L[ℝ] GaussianSpace :=
  (innerSL ℝ (groundVector Q)).smulRight (groundVector Q)

lemma projection_ae (Q : Frame a) {x : GaussianSpace} (h : ⇑x =ᵐ[m] f) :
    ⇑(projector Q x) =ᵐ[m] (fun z => dot f Q.G.unit * Q.G.unit z) := by
  have he : projector Q x = dot f Q.G.unit • groundVector Q := by
    rw [projector,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
      real_inner_comm,pairing_ae h (ground_ae Q)]
  rw [he]
  filter_upwards [Lp.coeFn_smul (dot f Q.G.unit) (groundVector Q),ground_ae Q] with z hz h₁
  rw [hz,Pi.smul_apply,h₁,smul_eq_mul]

theorem projector_idempotent (Q : Frame a) (x : GaussianSpace) :
    projector Q (projector Q x) = projector Q x := by
  have hn := (pairing_ae (ground_ae Q) (ground_ae Q)).trans
    ((dot_self _).trans Q.G.unit_norm)
  simp only [projector,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    real_inner_smul_right,hn,mul_one]

lemma subtract_ae {x y : GaussianSpace} (h : ⇑x =ᵐ[m] f) (k : ⇑y =ᵐ[m] g) :
    ⇑(x-y) =ᵐ[m] (fun z => f z - g z) := by
  filter_upwards [Lp.coeFn_sub x y,h,k] with z hz h₁ h₂
  rw [hz,Pi.sub_apply,h₁,h₂]

lemma op_bound {A B : GaussianSpace →L[ℝ] GaussianSpace} (hC : 0 ≤ C)
    (h : ∀ F, ‖A (inclusion F) - B (inclusion F)‖ ≤ C * ‖inclusion F‖) :
    ‖A-B‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  exact dense_inclusion.induction_on (p := fun y => ‖A y - B y‖ ≤ C * ‖y‖)
    x (isClosed_le (A.continuous.sub B.continuous).norm
      (continuous_const.mul continuous_norm)) h

lemma unperturbed (Q : Frame a) (hs : 0 < s) (ht : s ≤ T) :
    DominatedFlow Q s T (Mix.potential a) 0 :=
  ⟨ground_regime Q hs ht,Cost.refl _ _ _⟩

theorem projection_decay (Q : Frame a) (hs : 0 < s) (ht : s ≤ T) :
    ‖(unperturbed Q hs ht).evolution - projector Q‖ ≤ exp (-delta a * log (T/s)) := by
  let H := unperturbed Q hs ht
  have hT := hs.trans_le ht
  rw [show exp (-delta a * log (T/s)) = (s/T)^delta a by
    rw [rpow_def_of_pos (div_pos hs hT),log_div hs.ne' hT.ne',log_div hT.ne' hs.ne']
    congr 1; ring]
  refine op_bound (rpow_nonneg (div_nonneg hs.le hT.le) _) (fun F => ?_)
  obtain ⟨_,h⟩ := Covered.family Q hs (H.solution F)
    (by rw [H.start]; exact incoming_covered hs a F)
  have hi := h.rank_one ht
  rw [gauged_start hs (H.start F)] at hi
  rw [H.on_tests]
  exact compare_norm (subtract_ae (H.outcome_ae F) (projection_ae Q (inclusion_ae F)))
    (inclusion_ae F) (rpow_nonneg (div_nonneg hs.le hT.le) _) hi

lemma gauged_sub (a : ℝ) (u v : SpaceTime) (t : ℝ) :
    gauged a (fun r y => u r y-v r y) t =
      fun z => gauged a u t z - gauged a v t z := by
  ext x
  simp only [gauged,state,renorm,sub_div,mul_sub]

theorem perturbation (H : DominatedFlow Q s T V I) (hI : 0 ≤ I)
    (hu : Cost s T (Mix.potential a) V I) :
    ‖H.evolution - (unperturbed Q H.hs H.ht).evolution‖ ≤ exp I - 1 := by
  let G := unperturbed Q H.hs H.ht
  have hi := sub_nonneg.mpr (one_le_exp_iff.mpr hI)
  refine op_bound hi (fun F => ?_)
  obtain ⟨w,hk,he,hb⟩ := signed_difference H.toRegime G.toRegime
    (H.solution F) (G.solution F) ((H.start F).trans (G.start F).symm) hI H.cost hu
  have hc : Covered a s (w s) := by
    rw [he,H.start]
    exact (incoming_covered H.hs a F).abs
  obtain ⟨_,hw⟩ := hc.family Q H.hs hk
  have h := hw.gauged_le H.ht
  rw [gauged_abs H.hs he,normSq_abs,gauged_start H.hs (H.start F)] at h
  have hh := gauged_domination (u := fun t y => H.path F t y - G.path F t y)
    H.positive hb a
  rw [gauged_sub] at hh
  rw [H.on_tests,G.on_tests]
  apply compare_norm (subtract_ae (H.outcome_ae F) (G.outcome_ae F)) (inclusion_ae F) hi
  have h₁ := normSq_mono ((H.bounds F).1.sub (G.bounds F).1)
    ((hw.gauged_mem (right_mem_Icc.mpr H.ht)).const_mul (exp I-1)) hh
  rw [gauged_sq_mul] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))

lemma exponential_error (I : ℝ) : exp I - 1 ≤ I * exp I := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-I)) (exp_pos I).le
  rw [exp_neg,inv_mul_cancel₀ (exp_pos I).ne'] at h
  linarith only [h]

/-- (3.13), for any bounded measurable nonnegative killing rate in
physical coordinates with the specified two-sided cost in log time. -/
theorem rank_one_perturbation (H : DominatedFlow Q s T V I) (hI : 0 ≤ I)
    (hu : Cost s T (Mix.potential a) V I) :
    ‖H.evolution - projector Q‖ ≤ exp (-delta a * log (T/s)) + I * exp I := by
  have hl := norm_sub_le_norm_sub_add_norm_sub H.evolution
    (unperturbed Q H.hs H.ht).evolution (projector Q)
  rw [add_comm]
  exact hl.trans (add_le_add ((perturbation H hI hu).trans (exponential_error I))
    (projection_decay Q H.hs H.ht))

#print axioms StableHeat.Gap.projection_decay
#print axioms StableHeat.Gap.perturbation
#print axioms StableHeat.Gap.rank_one_perturbation

end StableHeat.Gap
