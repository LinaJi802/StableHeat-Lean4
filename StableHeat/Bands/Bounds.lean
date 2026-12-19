import StableHeat.Bands.Windows

/-! Equations u:bands and u:neighbor. The first estimate is valid for
every positive exponent, and the threshold need not be bounded by one. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE
variable {a h s τ b c C Q d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

theorem lower_moment (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hd : 0 < d) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      (∫ ω, low d b (amount X Y s h x ω) ∂P) ≤ C*b^(d+Qr a) := by
  obtain ⟨C,hC,hc⟩ := windows hx hy ha hτ
  obtain ⟨K,hK,hk⟩ := log_power (Geometric.time_pos ha) (half_pos hd)
  have he : 1 ≤ K := by simpa using hk 1 le_rfl
  have hf := factor_pos (rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (half_pos hd))
  exact ⟨_,mul_pos (mul_pos hf hC) hK,fun s hs h hh b hb x =>
    (hc s hs h hh x).low_bound (rpow_pos_of_pos hh _) (Q_pos ha).le hC.le he hd hk hb⟩

theorem upper_moment (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      (∫ ω, high (1-a) b (amount X Y s h x ω) ∂P) ≤ C*b^(1+Qr a-a) := by
  obtain ⟨C,hC,hc⟩ := windows hx hy ha hτ
  have he : 1-a+Qr a < 0 := by linarith [Q_lt ha]
  have hf := factor_pos (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) he)
  refine ⟨_,mul_pos hf (mul_pos hC (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (Qr a))),
    fun s hs h hh b hb x => ?_⟩
  rw [show 1+Qr a-a = 1-a+Qr a by ring]
  exact (hc s hs h hh x).high_bound (rpow_pos_of_pos hh _) hC.le (sub_neg.mpr ha.1) he hb

def below (b x y : ℝ) := if x ≤ b then y else 0
lemma below_nn (b x : ℝ) {y} (hy : 0 ≤ y) : 0 ≤ below b x y := by
  unfold below; split <;> simp [hy]
lemma below_meas {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (b) :
    Measurable (fun ω => below b (f ω) (g ω)) :=
  Measurable.ite (measurableSet_le hf measurable_const) hg measurable_const

lemma tilt (hb : 0 < b) {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    below b (x+y) (u+v) ≤ exp 1 * (exp (-(x/b))*u + exp (-(y/b))*v) := by
  unfold below
  split
  next h =>
    have he (z : ℝ) (hz : z ≤ b) : 1 ≤ exp 1 * exp (-(z/b)) := by
      rw [← exp_add,one_le_exp_iff]; linarith [(div_le_one hb).mpr hz]
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left hu (he x (by linarith)))
      (le_mul_of_one_le_left hv (he y (by linarith)))
  next => positivity

omit [IsProbabilityMeasure P] in
lemma tilt_estimate {F G : Ω → ℝ} (hc : 0 < c) (hh : 0 < h) (hb : 0 < b)
    (x : ℝ) (hm : Measurable (fun ω => below b (F ω+G ω) (amount X Y s (c*h) x ω)))
    (hf : ∀ ω, 0 ≤ F ω) (hg : ∀ ω, 0 ≤ G ω)
    {D : ℝ} (hx : JointBound P X a c C s h b x F) (hy : JointBound P Y a c D s h b x G) :
    Integrable (fun ω => below b (F ω+G ω) (amount X Y s (c*h) x ω)) P ∧
    (∫ ω, below b (F ω+G ω) (amount X Y s (c*h) x ω) ∂P) ≤
      exp 1 * (C+D)*b^(1+Qr a) := by
  have hi := (hx.1.add hy.1).const_mul (exp 1)
  have he (ω) := tilt hb (hf ω) (hg ω) (M_nn (mul_pos hc hh) x (X s ω))
    (M_nn (mul_pos hc hh) x (Y s ω))
  have hu := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (below_nn _ _ (amount_nn _ _ _ (mul_pos hc hh) _ _))]
    exact he ω)
  refine ⟨hu,(integral_mono hu hi he).trans ?_⟩
  rw [integral_const_mul,integral_add' hx.1 hy.1,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) (exp_pos _).le

theorem neighbor (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      Integrable (fun ω => below b (amount X Y s h x ω) (amount X Y s (c*h) x ω)) P ∧
      (∫ ω, below b (amount X Y s h x ω) (amount X Y s (c*h) x ω) ∂P) ≤ C*b^(1+Qr a) := by
  obtain ⟨C,hC,hx'⟩ := hx.joint ha hc 0 hτ
  obtain ⟨D,hD,hy'⟩ := hy.joint ha hc 0 hτ
  refine ⟨_,mul_pos (exp_pos 1) (add_pos hC hD),fun s hs h hh b hb x => ?_⟩
  have hm {r : ℝ} (hr : 0 < r) :=
    (heat_meas hx (hτ.le.trans hs) hr x).add (heat_meas hy (hτ.le.trans hs) hr x)
  exact tilt_estimate hc hh ((rpow_pos_of_pos hh _).trans_le hb) x
    (below_meas (hm hh) (hm (mul_pos hc hh)) _) (heat_nn _ _ hh _) (heat_nn _ _ hh _)
    ((hx' s hs h hh b hb x x (by simp)).1 h ⟨hh,le_rfl⟩)
    ((hy' s hs h hh b hb x x (by simp)).1 h ⟨hh,le_rfl⟩)

end StableHeat.Bands
