import StableHeat.Heat.Ode

/-!
# The self-similar solution and the upper bound for every finite point source
-/
noncomputable section
namespace StableHeat
open Set Real Filter Topology MeasureTheory Heat

lemma factor_power {a t x : ℝ} (ha : 1 < a) (ht : 0 < t) (hx : 0 ≤ x) :
    (t^(-p a) * x)^(a-1) = x^(a-1)/t := by
  rw [mul_rpow (rpow_nonneg ht.le _) hx,← rpow_mul ht.le,neg_mul,Heat.p_mul ha,
    rpow_neg ht.le,rpow_one,div_eq_mul_inv,mul_comm]

lemma power_factor {a t x : ℝ} (ha : 1 < a) (ht : 0 < t) (hx : 0 < x) :
    (t^(-p a) * x)^a = x^(a-1)/t * (t^(-p a)*x) := by
  rw [← factor_power ha ht hx.le,← rpow_add_one (mul_pos (rpow_pos_of_pos ht _) hx).ne',
    sub_add_cancel]

namespace Profile
variable {a t L : ℝ} (P : Profile a)

lemma even_abs (he : Function.Even P.F) (x) : P.F |x| = P.F x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,he x]

lemma le_center (he : Function.Even P.F) (x) : P.F x ≤ P.F 0 := by
  rw [← P.even_abs he x]
  exact P.falling self_mem_Ici (abs_nonneg x) (abs_nonneg x)

lemma w_bounded (he : Function.Even P.F) : Form.Bounded P.w := by
  refine ⟨P.continuous_w,fun x => ?_⟩
  rw [abs_of_pos (P.w_pos _)]
  exact rpow_le_rpow (P.pos x).le (P.le_center he x) (sub_nonneg.mpr P.range_a.1.le)

lemma D_odd (he : Function.Even P.F) : Function.Odd P.D := by
  intro x
  have h := (P.dF (-x)).comp x (hasDerivAt_id' x).neg
  have h' : HasDerivAt P.F (P.D (-x)*(-1)) x :=
    h.congr_of_eventuallyEq (.of_forall fun y => (he y).symm)
  linarith [(P.dF x).unique h']

lemma D_bound (he : Function.Even P.F) (x) : |P.D x| ≤ |x| * P.F x := by
  have e : |P.D (|x|)| = |P.D x| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,P.D_odd he x,abs_neg]
  rw [← e,← P.even_abs he x,abs_of_nonpos (P.D_nonpos (abs_nonneg _))]
  have h := P.flux_nonneg (abs_nonneg x)
  unfold flux at h
  linarith

theorem stationary (he : Function.Even P.F) : Heat.Stationary P.F P.w (p a) := by
  obtain ⟨C,hC,h⟩ := P.above (1/3) (by norm_num) (by norm_num)
  refine stationary_of_bounds P.dF ?_ (P.w_bounded he) P.pos hC (by norm_num : 0 < (1/3:ℝ))
    (le_refl (0:ℝ)) h (by simpa using P.D_bound he)
  intro x
  apply (P.ode x).congr_deriv
  rw [P.pow_eq]
  ring

def selfsimilar (t x : ℝ) := t^(-p a)*P.F (x/√t)

lemma self_pos (ht : 0 < t) (x) : 0 < P.selfsimilar t x :=
  mul_pos (rpow_pos_of_pos ht _) (P.pos _)

@[simp] lemma self_one (x) : P.selfsimilar 1 x = P.F x := by simp [selfsimilar]

lemma self_power (ht : 0 < t) (x) : P.selfsimilar t x ^ (a-1) = P.w (x/√t)/t :=
  factor_power P.range_a.1 ht (P.pos _).le

theorem trajectory (he : Function.Even P.F) :
    Trajectory P.selfsimilar (reaction a P.selfsimilar) := by
  have H : Trajectory P.selfsimilar
      (fun r x => -(P.w (x/√r)/r * P.selfsimilar r x)) := by
    simpa only [one_mul,selfsimilar] using! (P.stationary he).pure 1
  apply H.replace
  intro r hr x
  rw [reaction,selfsimilar,power_factor P.range_a.1 hr (P.pos _)]
  rfl

lemma small_time (L : ℝ) (ht : 0 < t) :
    ∃ s ∈ Ioc (0:ℝ) t, ∀ x, point L s x ≤ P.selfsimilar s x := by
  have hg := gamma_pos P.range_a
  have hz : Tendsto (fun s : ℝ => L*Form.Z*s^γ a) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun s : ℝ => s^γ a) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hg
    simpa only [mul_zero] using (tendsto_const_nhds (x := L*Form.Z)).mul hh
  have htop := hz.eventually (gt_mem_nhds (rpow_pos_of_pos hg (p a)))
  obtain ⟨s,h₁,hs,hst⟩ := (htop.and ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    ((show ∀ᶠ s in 𝓝 (0:ℝ), s < t from gt_mem_nhds ht).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨s,⟨hs,hst.le⟩,fun x => ?_⟩
  have e : L * (Form.Z/√s) = s^(-p a) * (L*Form.Z*s^γ a) := by
    rw [γ,rpow_sub hs,sqrt_eq_rpow,rpow_neg hs.le]
    field_simp [ne_of_gt (rpow_pos_of_pos hs (p a))]
  rw [point,K_scale hs,← mul_assoc,e,mul_assoc,selfsimilar]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁.le
    (weight_pos _).le).trans (P.below _)) (rpow_nonneg hs.le _)

theorem dominates (he : Function.Even P.F) (hL : 0 ≤ L) (ht : 0 < t) (x : ℝ) :
    pointV a L t x ≤ P.selfsimilar t x := by
  obtain ⟨s,hs,h⟩ := P.small_time L ht
  have hu := point_mild P.range_a hL
  exact (hu.trajectory P.range_a (Free.of_point hL)).nonlinear (P.trajectory he)
    P.range_a hs.1 hs.2 hu.nn (fun _ ht y => (P.self_pos ht y).le)
    (fun y => (hu.within.le _ hs.1 _).trans (h y)) x

end Profile
end StableHeat
