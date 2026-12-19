import StableHeat.Charge.Mark

/-! Stable dilation restores the comparison of the two concavity losses after mark integration. -/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}


lemma mode7 : Mode (7/8) := .inr (.inl rfl)
lemma mode4 : Mode (1/2) := .inr (.inr rfl)
lemma mode8 : Mode 1 := .inl rfl

lemma weight_scale (hk : 0 ≤ k) (hh : h ∈ Icc (0:ℝ) 1) (x z) :
    h * weight k x z ≤ weight k x (h*z) := by
  have he := convexOn_exp.2 (Set.mem_univ (-(x*z))) (Set.mem_univ (0:ℝ))
    hh.1 (sub_nonneg.mpr hh.2) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,mul_neg] at he
  rw [weight,weight,mul_left_comm,show x*(h*z) = h*(x*z) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hk

lemma charge_scale (hk : 0 ≤ k) (hv : 0 ≤ v) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hh : h ∈ Icc (0:ℝ) 1) :
    2*(charge (7/8) k v x z - charge (7/8) k v x (h*z)) ≤
    (1-h)*(charge (1/2) k v x z + 7/4*charge (7/8) k v x z) := by
  have hp := (weight_bd hk hx hz).1
  have hy := (weight_bd hk hx (mul_nonneg hh.1 hz)).1
  have h₁ := (loss_tangent mode7 hp hy).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (weight_scale hk hh x z) _)
      (elastic_nn mode7 hp))
  have h₂ := mul_le_mul_of_nonneg_left (loss_compare hp) (sub_nonneg.mpr hh.2)
  have h₃ : 2*(loss (7/8) (weight k x z)-loss (7/8) (weight k x (h*z))) ≤
      (1-h)*(loss (1/2) (weight k x z)+7/4*loss (7/8) (weight k x z)) := by
    linarith only [h₁,h₂]
  have hm := mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hz hh.2) hv)))
    (loss_nn mode7 hy)
  unfold charge
  linarith only [hm,mul_le_mul_of_nonneg_left h₃ (exp_pos (-(v*z))).le]

lemma real_dilate {f : ℝ → ℝ} (hc : 0 < c) (hm : Measurable f)
    (hi : Integrable f (nu a)) (hj : Integrable (fun z => f (c*z)) (nu a))
    (hn : ∀ z > 0, 0 ≤ f z) :
    (∫ z, f (c*z) ∂nu a) = c^a * ∫ z, f z ∂nu a := by
  have hp : 0 ≤ᵐ[nu a] f := (Levy.ae_pos a).mono hn
  have hq : 0 ≤ᵐ[nu a] (fun z => f (c*z)) := (Levy.ae_pos a).mono fun _ hz => hn _ (mul_pos hc hz)
  have he := Levy.dilate hc a hm.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,
    ← ofReal_integral_eq_lintegral_ofReal hj hq] at he
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (integral_nonneg_of_ae hp),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hq),ENNReal.toReal_ofReal (by positivity),
    rpow_neg hc.le] at hh
  rw [hh,mul_inv_cancel_left₀ (by positivity)]

lemma price_scale (ha : a ∈ Ioo (1:ℝ) 2) (hb : Mode b) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hx : 0 ≤ x) (hc : 0 < c) :
    Integrable (fun z => charge b k v x (c*z)) (nu a) ∧
    (∫ z, charge b k v x (c*z) ∂nu a) = c^a * price a b k v x := by
  have hi : Integrable (fun z => charge b k v x (c*z)) (nu a) := by
    rw [show (fun z => charge b k v x (c*z)) = charge b k (v*c) (x*c) by
      funext z; simp only [charge,weight,mul_assoc]]
    exact charge_int ha hb hk (mul_nonneg hv hc.le) (mul_nonneg hx hc.le)
  exact ⟨hi,real_dilate hc (by unfold charge loss gain weight; fun_prop)
    (charge_int ha hb hk hv hx) hi fun _ hz => charge_nn hb hk hx v hz.le⟩

lemma numeric (ha : 19/10 ≤ a) : (99/100:ℝ)^a ≤ 9811/10000 := by
  refine (rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 99/100)
    (by norm_num) ha).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num)
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 99/100)]
  norm_num

theorem price_ratio (ha : a ∈ Ioo (1:ℝ) 2) (hap : 19/10 ≤ a) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hx : 0 ≤ x) :
    101/50 * price a (7/8) k v x ≤ price a (1/2) k v x := by
  have hh : (99/100:ℝ) ∈ Ioc 0 1 := by constructor <;> norm_num
  obtain ⟨hi,he⟩ := price_scale ha mode7 hk hv hx hh.1
  have hj := charge_int ha mode7 hk hv hx
  have hu := charge_int ha mode4 hk hv hx
  have hl := integral_mono_ae ((hj.sub hi).const_mul 2)
    ((hu.add (hj.const_mul (7/4))).const_mul (1-99/100)) ((Levy.ae_pos a).mono fun _ hz =>
      charge_scale hk hv hx hz.le (Ioc_subset_Icc_self hh))
  simp only [integral_const_mul,Pi.add_apply,Pi.sub_apply,integral_sub hj hi,integral_add hu (hj.const_mul _),he] at hl
  have hq := mul_le_mul_of_nonneg_right (numeric hap) (price_nn a mode7 hk v hx)
  have hp := price_nn a mode7 hk v hx
  unfold price at *
  linarith only [hl,hq,hp]

end StableHeat.Growth
