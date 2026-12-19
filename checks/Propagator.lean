import checks.RankOne
import checks.Endpoints

/-! Realization of the Gaussian operator on the mass derivative itself.
The extension to all of L²(m) agrees with every covered Borel solution,
including those whose normalized profiles are not bounded. -/
noncomputable section
namespace StableHeat.Gap
open Set Filter Topology Real MeasureTheory Shooting Form Heat Mix
open scoped ENNReal NNReal
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

lemma Covered.mem (h : Covered a t (u t)) (ht : 0 < t) (hm : Measurable (u t)) :
    MemLp (gauged a u t) 2 m := by
  obtain ⟨_,_,hh⟩ := h
  exact (((ball_iff ht hm).mp (ball_of_bound hm ht hh)).1).const_mul _

theorem DominatedFlow.agrees (H : DominatedFlow Q s T V D)
    (h : Killed s T V u) (hb : Covered a s (u s))
    {x y : GaussianSpace} (hx : ⇑x =ᵐ[m] gauged a u s) (hy : ⇑y =ᵐ[m] gauged a u T) :
    H.evolution x = y := by
  have h₀ : ∀ z : GaussianSpace, ‖H.evolution z - y‖ ≤ exp D * ‖z-x‖ := by
    intro z
    refine dense_inclusion.induction_on (p := fun w =>
      ‖H.evolution w-y‖ ≤ exp D*‖w-x‖) z
      (isClosed_le (H.evolution.continuous.sub continuous_const).norm
        (continuous_const.mul (continuous_id'.sub continuous_const).norm)) ?_
    intro F
    rw [H.on_tests]
    apply compare_norm (subtract_ae (H.outcome_ae F) hy)
      (subtract_ae (inclusion_ae F) hx) (exp_pos _).le
    have hq := (regime_norm Q H.toRegime ((H.solution F).sub h) H.cost
      (by rw [H.start]; exact (incoming_covered H.hs a F).sub hb)).2
    rw [gauged_sub,gauged_sub,gauged_start H.hs (H.start F)] at hq
    exact hq
  have h₁ := h₀ x
  rw [sub_self,norm_zero,mul_zero] at h₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h₁)

lemma gaussian_coordinates (he : 0 < ε) (ht : 0 < t) (a) (g) (z) :
    wScaled a ε g t z =
      Form.Z * ε^(-Lambda a) * gauged a (B a (pulse a ε) g) t z := by
  have hz := Form.Z_pos
  have ht' := sqrt_pos_of_pos ht
  have hl := rpow_pos_of_pos ht (Lambda a)
  rw [wScaled_eq he ht,gauged,state,renorm,K_gauss ht,weight,neg_div,exp_neg,
    amp_eq _ ht,rpow_neg ht.le]
  field_simp

lemma covered_kernel (ht : 0 < t) (h : ∀ y, |f y| ≤ K t y) (a : ℝ) :
    Covered a t f := by
  have hz := Form.Z_pos
  have hp := rpow_pos_of_pos ht (Lambda a)
  refine ⟨t^Lambda a * Form.Z,by positivity,fun y => ?_⟩
  apply (h y).trans
  have he := (K_thin (Lambda a) ht y).le.trans (mul_le_mul_of_nonneg_left
    (bell_anti (Lambda a) ht (show (1:ℝ)/3 ≤ 1/2 by norm_num) y) hz.le)
  rw [rpow_neg ht.le] at he
  simpa only [mul_assoc] using (inv_mul_le_iff₀ hp).mp he

/-- Integrated one-sided comparison cost is uniform over all backgrounds. -/
lemma model_flow (M : Model a) (he : 0 < ε) (hs : ε ≤ s) (ht : s ≤ T)
    (hg : Data g) : DominatedFlow M.toFrame s T (rateAt a (pulse a ε) g) M.fee := by
  have H : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos a he).le,hg⟩
  refine ⟨regular_regime H (he.trans_le hs) ht,M.cover he hs ht ?_⟩
  intro r hr y
  have hp := (he.trans_le hs).trans_le hr.1
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow ((point_mild M.ha (pulse_pos a he).le).nn _ hp y)
      (H.dominates hp y) (sub_nonneg.mpr M.ha.1.le)) (zero_lt_one.trans M.ha.1).le

/-- The normalized evolution carries the scaled profile at the start to
the one at the end. The inequality bounds the operator norm
over the entire Hilbert space. -/
theorem profile_action (M : Model a) (he : 0 < ε) (hs : ε ≤ s) (ht : s ≤ T)
    (hg : Data g) :
    let U := (model_flow M he hs ht hg).evolution
    ‖U‖ ≤ exp M.fee ∧ ∃ x : GaussianSpace, ⇑x =ᵐ[m] wScaled a ε g s ∧
      ⇑(U x) =ᵐ[m] wScaled a ε g T := by
  let H := model_flow M he hs ht hg
  let u := B a (pulse a ε) g
  have A : Input a (pulse a ε) g := ⟨M.ha,(pulse_pos a he).le,hg⟩
  have h : Killed s T (rateAt a (pulse a ε) g) u := A.B_killed H.hs ht
  have hb : Covered a s (u s) := covered_kernel H.hs (fun y => by
    obtain ⟨hn,hb⟩ := A.B_bounds H.hs y
    exact (abs_of_nonneg hn).le.trans hb) _
  have hx := hb.mem H.hs (slice A.B_meas s)
  have hy := (regime_norm M.toFrame H.toRegime h H.cost hb).1
  have heq := H.agrees h hb hx.coeFn_toLp hy.coeFn_toLp
  let c := Form.Z * ε^(-Lambda a)
  refine ⟨H.op_norm,c • hx.toLp _,?_,?_⟩
  · filter_upwards [Lp.coeFn_smul c (hx.toLp _),hx.coeFn_toLp] with z hz hz'
    rw [hz,Pi.smul_apply,hz',smul_eq_mul,gaussian_coordinates he H.hs]
  · rw [map_smul,heq]
    filter_upwards [Lp.coeFn_smul c (hy.toLp _),hy.coeFn_toLp] with z hz hz'
    rw [hz,Pi.smul_apply,hz',smul_eq_mul,gaussian_coordinates he H.positive]

/-- (3.9), with a single parameter-dependent constant. -/
theorem propagator_bounds (M : Model a) :
    ∃ C > 0, ∀ ε (he : ε ∈ Ioc (0:ℝ) 1), ∀ s (hs : ε ≤ s), ∀ T (ht : s ≤ T),
      ∀ g (hg : Data g),
      ‖(model_flow M he.1 hs ht hg).evolution‖ ≤ C ∧
      ∃ hm : MemLp (wScaled a ε g s) 2 m, ‖hm.toLp _‖ ≤ C := by
  obtain ⟨D,hD,hd⟩ := M.gaussian_norm
  refine ⟨max (exp M.fee) D,lt_max_of_lt_right hD,?_⟩
  intro ε hε s hs T ht g hg
  obtain ⟨hm,hm'⟩ := hd _ hε _ hs _ hg
  exact ⟨(model_flow M hε.1 hs ht hg).op_norm.trans (le_max_left _ _),hm,
    hm'.trans (le_max_right _ _)⟩

#print axioms StableHeat.Gap.DominatedFlow.agrees
#print axioms StableHeat.Gap.profile_action
#print axioms StableHeat.Gap.propagator_bounds
end StableHeat.Gap
