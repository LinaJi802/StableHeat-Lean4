import StableHeat.Shooting.Branch

/-! Reflect the half-line trajectory at zero and recover the profile ODE. -/
noncomputable section
namespace StableHeat.Shooting
open Set Filter Real Topology

def mirror (f : ℝ → ℝ) (x : ℝ) := f |x|
def oddMirror (f : ℝ → ℝ) (x : ℝ) := if 0 ≤ x then f x else -f (-x)

lemma glue_deriv {f g h : ℝ → ℝ} {d : ℝ}
    (hs : ∀ x ≥ 0, h x = f x) (ht : ∀ x ≤ 0, h x = g x)
    (hf : HasDerivAt f d 0) (hg : HasDerivAt g d 0) : HasDerivAt h d 0 := by
  have a : HasDerivWithinAt h d (Ici 0) 0 :=
    hf.hasDerivWithinAt.congr_of_mem (fun t h => hs t h) self_mem_Ici
  have b : HasDerivWithinAt h d (Iic 0) 0 :=
    hg.hasDerivWithinAt.congr_of_mem (fun t h => ht t h) self_mem_Iic
  exact (a.union b).hasDerivAt (by simp)

lemma mirror_deriv {f d : ℝ → ℝ} (h : ∀ t ≥ 0, HasDerivAt f (d t) t)
    (hd : d 0 = 0) (x : ℝ) : HasDerivAt (mirror f) (oddMirror d x) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [oddMirror,ite_eq_right hx.not_ge]
    have der := (h (-x) (by linarith)).comp x (hasDerivAt_id' x).neg
    refine (der.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [mirror,abs_of_neg ht]
  · subst x
    rw [oddMirror,ite_eq_left le_rfl,hd]
    refine glue_deriv (f := f) (g := fun x => f (-x)) (fun t ht => by simp [mirror,abs_of_nonneg ht])
      (fun t ht => by simp [mirror,abs_of_nonpos ht]) (by simpa [hd] using h 0 le_rfl) ?_
    simpa [Function.comp_def,hd] using (h (-0) (by norm_num)).comp 0 (hasDerivAt_id' (0:ℝ)).neg
  · rw [oddMirror,ite_eq_left hx.le]
    apply (h x hx.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [mirror,abs_of_pos ht]

lemma oddMirror_deriv {f d : ℝ → ℝ} (h : ∀ t ≥ 0, HasDerivAt f (d t) t)
    (hf : f 0 = 0) (x : ℝ) : HasDerivAt (oddMirror f) (mirror d x) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [mirror,abs_of_neg hx]
    have der := ((h (-x) (by linarith)).comp x (hasDerivAt_id' x).neg).neg
    refine (der.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [oddMirror,ht.not_ge]
  · subst x
    rw [mirror,abs_zero]
    refine glue_deriv (f := f) (g := fun x => -f (-x))
      (fun t ht => by simp [oddMirror,ht]) ?_ (h 0 le_rfl) ?_
    · intro t ht
      rcases ht.eq_or_lt with rfl | h'
      · simp [oddMirror,hf]
      simp [oddMirror,h'.not_ge]
    · simpa [Function.comp_def] using!
        ((h (-0) (by norm_num)).comp 0 (hasDerivAt_id' (0:ℝ)).neg).neg
  · rw [mirror,abs_of_pos hx]
    apply (h x hx.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [oddMirror,ht.le]

lemma dexp_quad (d x : ℝ) :
    HasDerivAt (fun z => exp (d*z^2)) (2*d*x*exp (d*x^2)) x := by
  refine ((((hasDerivAt_id' x).pow 2).const_mul d).exp).congr_deriv ?_
  norm_num
  ring

namespace Branch
variable {a : ℝ} (B : Branch a)

lemma pos {x : ℝ} (hx : 0 ≤ x) : 0 < B.w x := by
  let d := (a-1)/2
  have he (t : ℝ) (ht : 0 ≤ t) := (B.dw t ht).mul (dexp_quad d t)
  have hup : B.w 0 * exp (d*0^2) ≤ B.w x * exp (d*x^2) := by
    apply inc_of_hasDeriv hx (f := fun t => B.w t * exp (d*t^2))
      (fun t ht => (he t ht.1).continuousAt.continuousWithinAt)
    intro t ht
    refine ⟨_,he t ht.1.le,?_⟩
    have h₁ := sub_pos.mpr B.ha.1
    have h₂ := B.bounds.nonneg t ht.1.le
    have h₃ := B.nonneg t ht.1.le
    have e : 0 ≤ (a-1)*B.u t*B.w t*exp (d*t^2) := by positivity
    unfold d at *
    linarith
  exact pos_of_mul_pos_left ((mul_pos ((gamma_pos B.ha).trans_le B.low) (exp_pos _)).trans_le hup)
    (exp_pos _).le

def f (t : ℝ) := B.w t ^ p a
def d (t : ℝ) := (B.u t - t) * B.f t

lemma f_pos {x : ℝ} (hx : 0 ≤ x) : 0 < B.f x := rpow_pos_of_pos (B.pos hx) _

lemma w_eq {x : ℝ} (hx : 0 ≤ x) : B.f x ^ (a-1) = B.w x := by
  rw [f,p,one_div,rpow_inv_rpow (B.nonneg x hx) (sub_pos.mpr B.ha.1).ne']

lemma df (t : ℝ) (ht : 0 ≤ t) : HasDerivAt B.f (B.d t) t := by
  have h := B.pos ht
  have a' := sub_pos.mpr B.ha.1
  refine ((B.dw t ht).rpow_const (p := p a) (.inl h.ne')).congr_deriv ?_
  unfold d f
  rw [rpow_sub_one h.ne']
  unfold p
  field_simp

@[simp] lemma d_zero : B.d 0 = 0 := by simp [d,B.init]

lemma dd (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt B.d (2*B.f t ^ a - 2 * p a * B.f t - t * B.d t) t := by
  refine (((B.du t ht).sub (hasDerivAt_id' t)).mul (B.df t ht)).congr_deriv ?_
  have h : B.f t ^ a = B.w t * B.f t := by
    rw [← B.w_eq ht,← rpow_add_one (B.f_pos ht).ne',sub_add_cancel]
  rw [h]
  unfold d γ
  simp only [Pi.sub_apply]
  ring

lemma f_anti : AntitoneOn B.f (Ici 0) :=
  fun _ hx _ hy h => rpow_le_rpow (B.nonneg _ hy) (B.decreasing hx hy h)
    (by linarith [one_lt_p B.ha])

lemma below {x : ℝ} (hx : 0 ≤ x) : γ a ^ p a * exp (-(x^2)/2) ≤ B.f x := by
  have inc : B.f 0 * exp ((1/2)*0^2) ≤ B.f x * exp ((1/2)*x^2) := by
    refine inc_of_hasDeriv hx (f := fun t => B.f t * exp ((1/2)*t^2))
      (fun t ht => ((B.df t ht.1).mul (dexp_quad (1/2) t)).continuousAt.continuousWithinAt) ?_
    intro t ht
    refine ⟨_,(B.df t ht.1.le).mul (dexp_quad (1/2) t),?_⟩
    have h := mul_nonneg (mul_nonneg (B.bounds.nonneg t ht.1.le) (B.f_pos ht.1.le).le)
      (exp_pos ((1/2)*t^2)).le
    unfold d
    linarith
  have h : γ a ^ p a ≤ B.f 0 :=
    rpow_le_rpow (gamma_pos B.ha).le B.low (by linarith [one_lt_p B.ha])
  rw [show -(x^2)/2 = -((1/2)*x^2) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  simpa using h.trans (by simpa using inc : B.f 0 ≤ _)

lemma above {d : ℝ} (hd : 1/4 < d) (hd' : d < 1/2) :
    ∃ C > 0, ∀ x ≥ 0, B.f x ≤ C * exp (-d*x^2) := by
  let c := 1-2*d
  have h0 : 0 < c := by unfold c; linarith
  have h1 : c < 1 := by unfold c; linarith
  have h2 : 0 < c*(1-c) := mul_pos h0 (by linarith)
  obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).eventually
      (eventually_gt_atTop ((2*p a+c)/(c*(1-c)))))).exists
  have h3 : 2*p a+c < c*(1-c)*R^2 := (div_lt_iff₀' h2).mp hR'
  let A := fun x => B.f x * exp (d*x^2)
  have dA (t) (ht : 0 ≤ t) := (B.df t ht).mul (dexp_quad d t)
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hR)
    (f := A) (fun t ht => (dA t ht.1).continuousAt.continuousWithinAt)
  refine ⟨A u, mul_pos (B.f_pos hu.1) (exp_pos _),?_⟩
  intro x hx
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  rcases le_total x R with h | h
  · exact hmax (show x ∈ Icc (0:ℝ) R from ⟨hx,h⟩)
  apply le_trans _ (hmax (right_mem_Icc.mpr hR))
  apply neg_le_neg_iff.mp
  refine inc_of_hasDeriv h (f := fun t => -A t)
    (fun t ht => (dA t (hR.trans ht.1)).neg.continuousAt.continuousWithinAt) ?_
  intro t ht
  have t0 := hR.trans ht.1.le
  refine ⟨_,(dA t t0).neg,?_⟩
  have h4 := B.bounds.slope c h0 h1 t t0 (h3.trans_le
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR t0).mpr ht.1.le) h2.le))
  have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos (B.f_pos t0) (exp_pos (d*t^2))).le
  unfold c at h5
  unfold Branch.d
  linarith

def asProfile : Profile a where
  range_a := B.ha
  F := mirror B.f
  D := oddMirror B.d
  pos := fun x => B.f_pos (abs_nonneg x)
  flat := by simp [oddMirror]
  falling := by
    intro x hx y hy h
    simpa only [mirror,abs_of_nonneg (show 0 ≤ x from hx),abs_of_nonneg (show 0 ≤ y from hy)]
      using B.f_anti hx hy h
  dF := mirror_deriv B.df B.d_zero
  ode := by
    intro x
    refine (oddMirror_deriv B.dd B.d_zero x).congr_deriv ?_
    unfold mirror oddMirror
    split
    · rename_i h
      rw [abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h)]
      ring
  below := fun x => by simpa only [sq_abs,mirror] using B.below (abs_nonneg x)
  above := by
    intro d hd hd'
    obtain ⟨C,hC,e⟩ := B.above hd hd'
    exact ⟨C,hC,fun x => by simpa only [mirror,sq_abs] using e _ (abs_nonneg x)⟩

theorem asProfile_w (x : ℝ) : B.asProfile.w x = B.w |x| :=
  B.w_eq (abs_nonneg x)

theorem asProfile_even : Function.Even B.asProfile.F := by
  intro x
  change B.f |(-x)| = B.f |x|
  rw [abs_neg]

end Branch

/-- A positive even solution of the profile equation with both Gaussian bounds
exists for every admissible exponent. This theorem concerns the stationary ODE. -/
theorem profile_exists {a : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ P : Profile a, Function.Even P.F := by
  obtain ⟨B⟩ := exists_branch ha
  exact ⟨B.asProfile,B.asProfile_even⟩

end StableHeat.Shooting
