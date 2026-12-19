import StableHeat.Physical.Characteristic

/-! The backward spatial weight relative to ψ dx. The bound is uniform
in the space variable, by the Gaussian exponential moment. -/
noncomputable section
namespace StableHeat.Physical
open Set Real Filter Topology MeasureTheory SPDE ProbabilityTheory Heat
variable {T t r h : ℝ} {f : ℝ → ℝ}

lemma ψ_bb : BB ψ := .of_nonneg ψ_meas (fun x => (ψ_pos x).le) ψ_le
lemma ψ_cont : Continuous ψ := by unfold ψ; fun_prop
lemma ψ_shift (x y : ℝ) : ψ (x+y) ≤ ψ x * (exp y+exp (-y)) := by
  have he : √(1+x^2) ≤ √(1+(x+y)^2) + |y| := by
    have h := Jump.N_add 1 (x+y) 0 (-y)
    simpa [Jump.N,sqrt_sq_eq_abs] using h
  refine (show ψ (x+y) ≤ ψ x*exp |y| from ?_).trans
    (mul_le_mul_of_nonneg_left ?_ (ψ_pos x).le)
  · rw [ψ,ψ,← exp_add,exp_le_exp]; linarith only [he]
  · rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hy]; exact le_add_of_nonneg_left (exp_pos _).le

lemma normal_moment (b : ℝ) : (∫ y, exp (b*y) ∂Form.m) = exp (b^2/2) := by
  change mgf (fun y : ℝ => y) (gaussianReal 0 1) b = _
  rw [mgf_fun_id_gaussianReal]; simp

lemma ψ_gaussian (ht : 0 ≤ t) (x : ℝ) : P t ψ x ≤ ψ x*(2*exp (t/2)) := by
  have h₁ : Integrable (fun y => exp (√t*y)) Form.m := integrable_exp_mul_gaussianReal _
  have h₂ : Integrable (fun y => exp (-√t*y)) Form.m := integrable_exp_mul_gaussianReal _
  refine (integral_mono (ψ_bb.integral t x) ((h₁.add h₂).const_mul (ψ x)) ?_).trans_eq ?_
  · intro y
    simp only [Pi.add_apply,neg_mul]; exact ψ_shift _ _
  · simp only [Pi.add_apply]
    rw [integral_const_mul,integral_add h₁ h₂,normal_moment,normal_moment,neg_sq,sq_sqrt ht,two_mul]

def omega (T r : ℝ) := P (T+1-r) ψ
def ratio (T r x : ℝ) := omega T r x / ψ x
def unitCap (T : ℝ) := 2*exp ((T+1)/2)

lemma unitCap_pos (T) : 0 < unitCap T := by unfold unitCap; positivity
lemma omega_bb (T r) : BB (omega T r) := ψ_bb.propagate _
lemma omega_pos (T r x) : 0 < omega T r x := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (ψ_pos _).le)
    (ψ_bb.integral (T+1-r) x)).mpr
  have he : Function.support (fun y => ψ (x+√(T+1-r)*y)) = univ := by
    ext y; simp [Function.mem_support,(ψ_pos _).ne']
  rw [he]; simp
lemma omega_le (T r x) : omega T r x ≤ 1 := by
  refine (P_mono ψ_bb (.const 1) ψ_le _ _).trans_eq (P_const _ _ _)
lemma ratio_pos (T r x) : 0 < ratio T r x := div_pos (omega_pos _ _ _) (ψ_pos _)
lemma ratio_bound (hr : r ∈ Icc 0 (T+1)) (x) : ratio T r x ≤ unitCap T := by
  rw [ratio,div_le_iff₀ (ψ_pos x),mul_comm]
  refine (ψ_gaussian (sub_nonneg.mpr hr.2) x).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)) (ψ_pos _).le)
  linarith only [hr.1]

lemma mratio {S : Type*} [MeasurableSpace S] {r x : S → ℝ} (T)
    (hr : Measurable r) (hx : Measurable x) : Measurable (fun w => ratio T (r w) (x w)) :=
  (param_P (measurable_const.sub hr) hx (Geometric.mconst ψ_meas)).div (ψ_meas.comp hx)

lemma omega_back (hh : 0 ≤ h) (hr : r+h ≤ T+1) :
    P h (omega T (r+h)) = omega T r := by
  ext x
  rw [omega,semigroup ψ_bb hh (sub_nonneg.mpr hr),show h+(T+1-(r+h)) = T+1-r by ring]
  rfl

lemma weighted (T r) (f : ℝ → ℝ) :
    (∫ x, ratio T r x * f x ∂spatialWeight) = ∫ x, omega T r x * f x := by
  rw [spatialWeight,integral_withDensity_eq_integral_toReal_smul ψ_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (ψ_pos _).le,smul_eq_mul,ratio,← mul_assoc,
    mul_div_cancel₀ _ (ψ_pos _).ne']

lemma weight_int (T r) (f : ℝ → ℝ) :
    Integrable (fun x => ratio T r x*f x) spatialWeight ↔ Integrable (fun x => omega T r x*f x) := by
  rw [spatialWeight,integrable_withDensity_iff_integrable_smul' ψ_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ψ_pos _).le,smul_eq_mul,ratio,← mul_assoc,
    mul_div_cancel₀ _ (ψ_pos _).ne']

end StableHeat.Physical
