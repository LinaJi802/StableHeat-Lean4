import StableHeat.Heat.PointLimit
import StableHeat.Heat.Scaling

/-! Spatially constant solutions and the universal bound at positive times. -/
noncomputable section
namespace StableHeat.Heat
open Real Set MeasureTheory Topology Filter
variable {a C t : ℝ} {f : ℝ → ℝ}

def constantV (a C t : ℝ) := (C^(1-a)+(a-1)*t)^(-p a)

lemma constantV_zero (ha : 1 < a) (hC : 0 < C) : constantV a C 0 = C := by
  rw [constantV,mul_zero,add_zero,← rpow_mul hC.le,
    show (1-a)*(-p a) = 1 by linarith only [p_mul ha],rpow_one]

lemma constantV_arg (ha : 1 < a) (hC : 0 < C) (ht : 0 ≤ t) :
    0 < C^(1-a)+(a-1)*t :=
  add_pos_of_pos_of_nonneg (rpow_pos_of_pos hC _) (mul_nonneg (sub_pos.mpr ha).le ht)

lemma constantV_deriv (ha : 1 < a) (hC : 0 < C) (ht : 0 ≤ t) :
    HasDerivAt (constantV a C) (-(constantV a C t ^ a)) t := by
  have hp := constantV_arg ha hC ht
  have hd := (((hasDerivAt_id' t).const_mul (a-1)).const_add (C^(1-a))).rpow_const
    (p := -p a) (.inl hp.ne')
  apply hd.congr_deriv
  rw [constantV,← rpow_mul hp.le,show -p a*a = -p a-1 by linarith only [p_mul ha]]
  rw [mul_one]
  linear_combination -((C^(1-a)+(a-1)*t)^(-p a-1)) * p_mul ha

lemma constant_mild (ha : 1 < a) (hC : 0 < C) :
    Mild a (datum (fun _ => C)) (fun s _ => constantV a C s) := by
  refine Mild.of_standard _ (by unfold Function.uncurry constantV; fun_prop)
    (fun _ hs _ => rpow_nonneg (constantV_arg ha hC hs.le).le _) ?_
  intro r hr x
  have hc : ContinuousOn (constantV a C) (Icc 0 r) :=
    fun _ ht => (constantV_deriv ha hC ht.1).continuousAt.continuousWithinAt
  have hd := (hc.rpow_const (fun _ _ => .inr (zero_lt_one.trans ha).le)).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc
    (fun t ht => constantV_deriv ha hC ht.1.le) (hd.intervalIntegrable_of_Icc hr.le)
  rw [constantV_zero ha hC,intervalIntegral.integral_of_le hr.le,integral_neg] at he
  simp only [datum,P_const]
  linarith only [he]

lemma constant_data (hC : 0 ≤ C) : Data (fun _ => C) := ⟨BB.const _,fun _ => hC⟩

lemma Data.constant_bound (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2)
    (hC : 0 < C) (hb : ∀ x, f x ≤ C) (ht : 0 < t) (x) :
    functionV a f t x ≤ constantV a C t := by
  apply (h.ordered (constant_data hC.le) ha hb t x).trans_eq
  exact congrFun (unique ha (Free.of_function (BB.const C) (fun _ => hC.le))
    ((constant_data hC.le).mild ha) (constant_mild ha.1 hC) ht) x

theorem Data.universal (h : Data f) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (x) :
    functionV a f t x ≤ (a-1)^(-p a)*t^(-p a) := by
  obtain ⟨B,hb⟩ := h.bound
  have hC := (lt_max_of_lt_right (show (0:ℝ) < 1 by norm_num) : 0 < max B 1)
  have hp := (zero_lt_one.trans (one_lt_p ha)).le
  have hv := sub_pos.mpr ha.1
  refine (h.constant_bound ha hC (fun y => (le_abs_self _).trans
    ((hb y).trans (le_max_left _ _))) ht x).trans ?_
  rw [constantV,← mul_rpow hv.le ht.le]
  exact rpow_le_rpow_of_nonpos (mul_pos hv ht) (le_add_of_nonneg_left (by positivity))
    (neg_nonpos.mpr hp)

end StableHeat.Heat
