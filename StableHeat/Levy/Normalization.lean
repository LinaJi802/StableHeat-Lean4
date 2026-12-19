import StableHeat.Levy.Measure

/-!
# The two normalizations (eq:levy)

We integrate the Gamma identity twice. Positivity at each step gives
integrability before applying Fubini, including at the singular endpoint.
-/
noncomputable section
namespace StableHeat.Levy
open Set Real Filter MeasureTheory
variable {a t v A : ℝ}

lemma tilted_second (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) :
    ∫ z, z^2*exp (-(t*z)) ∂nu a = a*(a-1)*t^(a-2) := by
  rw [integral_nu ha]
  have hp := sub_pos.mpr ha.2
  have e : (∫ z in Ioi (0:ℝ), z^(-1-a)*(z^2*exp (-(t*z)))) =
      ∫ z in Ioi (0:ℝ), z^(2-a-1)*exp (-(t*z)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    rw [← mul_assoc,← rpow_add_natCast (ne_of_gt hz),show -1-a+(↑(2:ℕ):ℝ) = 2-a-1
      by push_cast; ring]
  rw [e,integral_rpow_mul_exp_neg_mul_Ioi hp ht,one_div,inv_rpow ht.le,← rpow_neg ht.le,
    show -(2-a) = a-2 by ring,cAlpha]
  have hΓ := Gamma_pos_of_pos hp
  field_simp

lemma integrate_rate {f : ℝ → ℝ → ℝ} {g h : ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hn : ∀ t > 0, ∀ z > 0, 0 ≤ f t z)
    (hg : ∀ t > 0, ∫ z, f t z ∂nu a = g t) (hp : ∀ t > 0, 0 < g t)
    (hh : ∀ z, ∫ t in Ioc 0 v, f t z = h z)
    (hA : ∫ t in Ioc 0 v, g t = A) (hA' : 0 < A) :
    ∫ z, h z ∂nu a = A := by
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 v)).prod (nu a)) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Integrable.of_integral_ne_zero (by
        change (∫ z, f t z ∂nu a) ≠ 0
        rw [hg _ ht.1]
        exact (hp _ ht.1).ne')
    · refine (Integrable.of_integral_ne_zero (ne_of_eq_of_ne hA hA'.ne')).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [← hg _ ht.1]
      refine integral_congr_ae ?_
      filter_upwards [ae_pos a] with z hz
      exact (Real.norm_of_nonneg (hn t ht.1 z hz)).symm
  rw [← funext hh,← integral_integral_swap hi,← hA]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ ht => hg _ ht.1

lemma first_primitive (hv : 0 ≤ v) (z : ℝ) :
    (∫ t in Ioc 0 v, z^2*exp (-(t*z))) = z*(1-exp (-(v*z))) := by
  let f := fun t => -z*exp (-(t*z))
  have h (t : ℝ) : HasDerivAt f (z^2*exp (-(t*z))) t := by
    apply ((((hasDerivAt_id' t).mul_const z).neg.exp).const_mul (-z)).congr_deriv
    simp only [Pi.neg_apply]
    ring
  rw [← intervalIntegral.integral_of_le hv,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) ((show Continuous (fun t => z^2*exp (-(t*z))) by fun_prop).intervalIntegrable
      _ _)]
  simp only [f,zero_mul,neg_zero,exp_zero]
  ring

lemma second_primitive (hv : 0 ≤ v) (z : ℝ) :
    (∫ t in Ioc 0 v, z*(1-exp (-(t*z)))) = exp (-(v*z))-1+v*z := by
  let f := fun t => exp (-(t*z))+t*z
  have h (t : ℝ) : HasDerivAt f (z*(1-exp (-(t*z)))) t := by
    apply ((((hasDerivAt_id' t).mul_const z).neg.exp).add ((hasDerivAt_id' t).mul_const z)).congr_deriv
    simp only [Pi.neg_apply]
    ring
  rw [← intervalIntegral.integral_of_le hv,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) ((show Continuous (fun t => z*(1-exp (-(t*z)))) by fun_prop).intervalIntegrable
      _ _)]
  simp only [f,zero_mul,neg_zero,exp_zero]
  ring

theorem first (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) :
    ∫ z, z*(1-exp (-(v*z))) ∂nu a = a*v^(a-1) := by
  have hp := sub_pos.mpr ha.1
  have ha' := zero_lt_one.trans ha.1
  rcases hv.eq_or_lt with rfl|hv
  · simp [zero_rpow hp.ne']
  refine integrate_rate (f := fun t z => z^2*exp (-(t*z)))
    (by unfold Function.uncurry; fun_prop) (fun _ _ _ _ => by positivity)
    (fun _ ht => tilted_second ha ht) (fun _ ht => by positivity)
    (first_primitive hv.le) ?_ (by positivity)
  rw [integral_const_mul,power_Ioc (by linarith [ha.1]) hv.le,show a-2+1=a-1 by ring]
  field_simp

theorem laplace (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) :
    ∫ z, exp (-(v*z))-1+v*z ∂nu a = v^a := by
  have ha' := zero_lt_one.trans ha.1
  rcases hv.eq_or_lt with rfl|hv
  · simp [zero_rpow ha'.ne']
  refine integrate_rate (f := fun t z => z*(1-exp (-(t*z))))
    (by unfold Function.uncurry; fun_prop) (fun _ ht _ hz => mul_nonneg hz.le
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos ht hz).le))))
    (fun _ ht => first ha ht.le) (fun _ ht => by positivity)
    (second_primitive hv.le) ?_ (by positivity)
  rw [integral_const_mul,power_Ioc (by linarith) hv.le,sub_add_cancel,mul_div_cancel₀ _ ha'.ne']

theorem normalization (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) :
    (∫ z, exp (-(v*z))-1+v*z ∂nu a) = v^a ∧
    (∫ z, z*(1-exp (-(v*z))) ∂nu a) = a*v^(a-1) :=
  ⟨laplace ha hv,first ha hv⟩

lemma cancels (ha : a ∈ Ioo (1:ℝ) 2) (hv : 0 ≤ v) {u : ℝ} (hu : 0 ≤ u) :
    ∫ z, exp (-(v*u^(1/a)*z))-1+v*u^(1/a)*z ∂nu a = v^a*u := by
  rw [laplace ha (mul_nonneg hv (rpow_nonneg hu _)),mul_rpow hv (rpow_nonneg hu _),
    ← rpow_mul hu,one_div,inv_mul_cancel₀ (zero_lt_one.trans ha.1).ne',rpow_one]

end StableHeat.Levy
