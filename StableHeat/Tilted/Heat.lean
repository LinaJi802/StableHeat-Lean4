import StableHeat.Gain
import StableHeat.Screen

/-! Free heat approximation for a bounded absorption test. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma heat_cap (hf : Data f) (hb : ∀ y, f y ≤ C) (t x) : Heat.P t f x ≤ C :=
  (P_mono hf.toBB (BB.const C) hb t x).trans_eq (P_const ..)

lemma react_cap (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hb : ∀ y, f y ≤ C) (ht : 0 ≤ t) (x) :
    (1-t*C^(a-1))*Heat.P t f x ≤ functionV a f t x := by
  have hC := (hf.nn 0).trans (hb _)
  have h (r y) : functionV a f r y ^ a ≤ C^(a-1)*Heat.P r f y := by
    have hn := (hf.sol ha r).nn y
    have he := hf.le ha r y
    rw [show functionV a f r y ^ a = functionV a f r y ^ (a-1) * functionV a f r y by
      rcases hn.eq_or_lt with e|e
      · rw [← e,zero_rpow (zero_lt_one.trans ha.1).ne',mul_zero]
      rw [← rpow_add_one e.ne' (a-1),sub_add_cancel]]
    exact mul_le_mul (rpow_le_rpow hn (he.trans (heat_cap hf hb r y)) (sub_nonneg.mpr ha.1.le))
      he hn (by positivity)
  rw [hf.eqn ha]
  have hp : (∫ r in Ioc 0 t, Heat.P (t-r) (fun y => functionV a f r y ^ a) x) ≤
      ∫ _ in Ioc 0 t, C^(a-1)*Heat.P t f x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun r =>
      P_nonneg (fun y => rpow_nonneg ((hf.sol ha r).nn y) _) _ _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply (P_mono ((hf.sol ha r).toBB.pow (zero_le_one.trans ha.1.le) (hf.sol ha r).nn)
      ((hf.toBB.propagate r).scale _) (h r) (t-r) x).trans_eq
    rw [P_scale,semigroup hf.toBB (sub_nonneg.mpr hr.2) hr.1.le,sub_add_cancel]
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left ht,smul_eq_mul] at hp
  linarith

def observe (μ : State) (f : ℝ → ℝ) := exp (-eval μ f)
lemma obs_mem (μ : State) (hf : Data f) : observe μ f ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (eval_nn μ hf.nn))⟩

lemma exp_near (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (h : (1-d)*x ≤ y) :
    exp (-y) ≤ exp (-x)+2*d := by
  by_cases hb : 1/2 ≤ d
  · linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hy),exp_pos (-x)]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos (-y)).le
  rw [← exp_add,show y-x + -y = -x by ring] at he
  have hu : x-y ≤ 2*d*y := by nlinarith [mul_nonneg hd (show 0 ≤ 2*y-x by nlinarith)]
  have hl : y*exp (-y) ≤ 1 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [add_one_le_exp y]
  linarith [mul_le_mul_of_nonneg_left hl hd,mul_le_mul_of_nonneg_right hu (exp_pos (-y)).le]

lemma obs_near (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hb : ∀ y, f y ≤ C)
    (ht : 0 ≤ t) (μ : State) :
    observe μ (functionV a f t) ∈ Icc (observe μ (Heat.P t f))
      (observe μ (Heat.P t f)+2*(t*C^(a-1))) := by
  have hc := (hf.nn 0).trans (hb 0)
  have hu := hf.toBB.propagate t
  have hv := (hf.sol ha t).toBB
  refine ⟨exp_le_exp.mpr (neg_le_neg (integral_mono hv.integrable hu.integrable (hf.le ha t))),
    exp_near (eval_nn _ (P_nonneg hf.nn _)) (eval_nn _ (hf.sol ha t).nn) (by positivity) ?_⟩
  rw [← eval_scale]
  exact integral_mono (hu.scale _).integrable hv.integrable (react_cap ha hf hb ht)

end StableHeat.Growth
