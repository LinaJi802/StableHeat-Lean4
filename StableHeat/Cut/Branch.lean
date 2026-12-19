import StableHeat.Cut.Error

/-! The whole jump law, including the quantitative estimate on the
Laplace exponent. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE.Dynkin Levy Poisson
open scoped ENNReal
variable {a d x y v : ℝ}

theorem image_law (ha : 0 < a) (hd : 0 < d) (hx : 0 ≤ x) {f : ℝ → ℝ≥0∞}
    (hm : Measurable f) (hf : f 0 = 0) :
    (∫⁻ z, f (J a d x z) ∂nu a) =
      ENNReal.ofReal x * ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (cAlpha a*(r+d)^(-1-a)) * f r := by
  rw [show (fun z => f (J a d x z)) = fun z => f (max (root a x*z-d) 0) from rfl,
    rescale (f := fun r => f (max (r-d) 0)) ha hx (by fun_prop)
      (by simp [hd.le,hf]),nu,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self _ d]
  apply lintegral_congr
  intro r
  rcases le_or_gt r 0 with hr|hr
  · rw [indicator_of_notMem (show r ∉ Ioi (0:ℝ) from not_lt.mpr hr)]
    by_cases hr' : 0 < r+d
    · rw [indicator_of_mem (show r+d ∈ Ioi (0:ℝ) from hr'),Pi.mul_apply,add_sub_cancel_right,max_eq_right hr,hf,mul_zero]
    · rw [indicator_of_notMem (show r+d ∉ Ioi (0:ℝ) from hr')]
  · rw [indicator_of_mem (show r+d ∈ Ioi (0:ℝ) from add_pos hr hd),
      indicator_of_mem (show r ∈ Ioi (0:ℝ) from hr),Pi.mul_apply,add_sub_cancel_right,max_eq_left hr.le]

def ψ (a d v : ℝ) := ∫ z, κ (v*max (z-d) 0) ∂nu a

lemma kdiff (hx : 0 ≤ y) (h : y ≤ x) : κ x-κ y ≤ (x-y)*x := by
  have _ := hx
  have hu : κ x - x*x ≤ κ y - y*x := by
    suffices h₁ : x*x - κ x ≥ y*x - κ y from by linarith
    refine inc_of_hasDeriv (f := fun t => t*x-κ t) h (by unfold κ; fun_prop) ?_
    intro t ht
    refine ⟨_,((hasDerivAt_id' t).mul_const x).sub
      (((hasDerivAt_id' t).neg.exp.sub_const _).add (hasDerivAt_id' t)),?_⟩
    simp only [Pi.neg_apply]
    linarith [ht.2,add_one_le_exp (-t)]
  linarith

lemma ψ_bounds (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hv : 0 ≤ v) :
    Integrable (fun z => κ (v*max (z-d) 0)) (nu a) ∧
    0 ≤ v^a-ψ a d v ∧ v^a-ψ a d v ≤ v^2*mixed a d := by
  have hi : Budget (nu a) (fun z => κ (v*z)) (v^a) :=
    ⟨ae_of_all _ fun _ => κ_nn _,SPDE.Ito.κ_int ha hv,(laplace ha hv).le⟩
  have hj : Budget (nu a) (fun z => κ (v*max (z-d) 0)) (v^a) := by
    refine hi.mono (by unfold κ; fun_prop) (ae_of_all _ fun _ => κ_nn _) ?_
    filter_upwards [ae_pos a] with z hz
    exact κ_mono (mul_nonneg hv (le_max_right _ _))
      (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hd.le) hz.le) hv)
  refine ⟨hj.int,sub_nonneg.mpr hj.le,?_⟩
  have hk := Integrable.of_integral_ne_zero ((mixed_mean ha hd).trans_ne (mixed_pos ha hd).ne')
  rw [ψ,← show (∫ z, κ (v*z) ∂nu a) = v^a from laplace ha hv,
    ← mixed_mean ha hd,← integral_const_mul,← integral_sub hi.int hj.int]
  refine integral_mono_ae (hi.int.sub hj.int) (hk.const_mul _) ?_
  filter_upwards [ae_pos a] with z hz
  refine (kdiff (mul_nonneg hv (le_max_right (z-d) 0))
    (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hd.le) hz.le) hv)).trans_eq ?_
  rcases le_total z d with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring


theorem branch (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    (∫ z, κ (v*J a d x z) ∂nu a) = x*ψ a d v ∧
    0 ≤ v^a-ψ a d v ∧ v^a-ψ a d v ≤ v^2*mixed a d := by
  obtain ⟨hi,hb⟩ := ψ_bounds ha hd hv
  refine ⟨?_,hb⟩
  unfold J
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => κ_nn _)
      (by unfold κ root; fun_prop),
    rescale (f := fun r => ENNReal.ofReal (κ (v*max (r-d) 0))) (zero_lt_one.trans ha.1) hx
      (by unfold κ; fun_prop) (by simp [hd.le]), ENNReal.toReal_mul,ENNReal.toReal_ofReal hx,
    ψ,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => κ_nn _) hi.aestronglyMeasurable]

end StableHeat.Cut
