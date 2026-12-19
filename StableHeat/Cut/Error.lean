import StableHeat.Cut.Effective

/-! Exact quadratic error and a mixed first/second moment used to
estimate the error in the branching mechanism. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE.Dynkin Levy
open scoped ENNReal
variable {a d x : ℝ}

def mixed (a d : ℝ) := cAlpha a * d^(2-a)*(1/(2-a)+1/(a-1))
lemma mixed_pos (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) : 0 < mixed a d := by
  have := c_pos ha
  have := sub_pos.mpr ha.1
  have := sub_pos.mpr ha.2
  unfold mixed; positivity

lemma split (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) {f g : ℝ → ℝ}
    (hi : IntegrableOn g (Ioi d) (nu a))
    (hl : ∀ z ∈ Ioc (0:ℝ) d, f z = z^2) (hr : ∀ z ∈ Ioi d, f z = g z) :
    (∫ z, f z ∂nu a) = cAlpha a*d^(2-a)/(2-a) + ∫ z in Ioi d, g z ∂nu a := by
  have hp := c_pos ha
  have hu := sub_pos.mpr ha.2
  have hj : IntegrableOn (fun z => z^2) (Ioc 0 d) (nu a) :=
    Integrable.of_integral_ne_zero ((small ha hd).trans_ne (by positivity))
  have he : (Ioi (0:ℝ)) =ᵐ[nu a] univ := (ae_eq_univ.mpr (ae_pos a))
  rw [← setIntegral_univ,← setIntegral_congr_set he,← Ioc_union_Ioi_eq_Ioi hd.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hj.congr_fun (fun z hz => (hl z hz).symm) measurableSet_Ioc)
      (hi.congr_fun (fun z hz => (hr z hz).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc hl,setIntegral_congr_fun measurableSet_Ioi hr,small ha hd]

lemma quadratic (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    (∫ z, (min z d)^2 ∂nu a) = err a d := by
  have hi : IntegrableOn (fun _ => d^2) (Ioi d) (nu a) := by
    simpa only [mul_one] using! (tail_int ha hd).const_mul (d^2)
  rw [split ha hd hi (fun _ h => by rw [min_eq_left h.2])
    (fun _ h => by rw [min_eq_right (le_of_lt h)]),
    show (∫ _ in Ioi d, d^2 ∂nu a) = d^2*(∫ _ in Ioi d, (1:ℝ) ∂nu a) by
      rw [← integral_const_mul]; simp only [mul_one],tail ha hd,err,rpow_sub hd,rpow_neg hd.le]
  norm_num; ring

lemma mixed_mean (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) :
    (∫ z, min z d*z ∂nu a) = mixed a d := by
  rw [split ha hd (g := fun z => d*z) ((large_int ha hd).const_mul d)
    (fun _ h => by rw [min_eq_left h.2,pow_two])
    (fun _ h => by rw [min_eq_right (le_of_lt h)]),
    integral_const_mul,large ha hd,mixed,show 2-a=1-a+1 by ring,rpow_add_one hd.ne']
  ring

lemma J_error (a x d z) : root a x*z - J a d x z = min (root a x*z) d := by
  rcases le_total (root a x*z) d with h|h
  · rw [J,min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
  · rw [J,min_eq_right h,max_eq_left (sub_nonneg.mpr h),sub_sub_cancel]

theorem square_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hx : 0 ≤ x) :
    (∫⁻ z, ENNReal.ofReal ((root a x*z-J a d x z)^2) ∂nu a) =
      ENNReal.ofReal (x*err a d) := by
  have hi := Integrable.of_integral_ne_zero ((quadratic ha hd).trans_ne (err_pos ha hd).ne')
  simp_rw [J_error]
  rw [ENNReal.ofReal_mul hx,← quadratic ha hd,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact rescale (f := fun r => ENNReal.ofReal ((min r d)^2)) (zero_lt_one.trans ha.1) hx
    (by fun_prop) (by simp [hd.le])

end StableHeat.Cut
