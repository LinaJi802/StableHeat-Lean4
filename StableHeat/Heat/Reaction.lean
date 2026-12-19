import StableHeat.Heat.Factor

/-! Order bounds for the absorption term and its exponentially tilted form. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology
variable {a c t s : ℝ} {Q R u v : SpaceTime}

def reaction (a : ℝ) (u : SpaceTime) (t x : ℝ) := -(u t x ^ a)
def tilted (a c : ℝ) (u : SpaceTime) (t x : ℝ) := E c t * (k c t * u t x - u t x ^ a)
def weighted (c : ℝ) (u : SpaceTime) (t x : ℝ) := E c t * u t x

/-- The usual nonnegative mild solution, with no a priori regularity estimates. -/
structure Mild (a : ℝ) (Q u : SpaceTime) : Prop where
  meas : Measurable (Function.uncurry u)
  nn : ∀ t > 0, ∀ x, 0 ≤ u t x
  eqn : Evolves Q (reaction a u) u

structure Within (Q u : SpaceTime) : Prop where
  meas : Measurable (Function.uncurry u)
  nn : ∀ t > 0, ∀ x, 0 ≤ u t x
  le : ∀ t > 0, ∀ x, u t x ≤ Q t x

structure Cap (a : ℝ) (Q : SpaceTime) (c : ℝ) : Prop where
  expnt : a ∈ Ioo (1:ℝ) 2
  free : Free Q
  pos : 0 ≤ c
  cap : ∀ t > 0, ∀ x, a*(Q t x)^(a-1) ≤ k c t

lemma Mild.within (hu : Mild a Q u) : Within Q u := by
  refine ⟨hu.meas,hu.nn,fun t ht x => ?_⟩
  rw [hu.eqn _ ht]
  apply add_le_of_nonpos_right
  apply integral_nonpos_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact integral_nonpos fun _ => neg_nonpos.mpr (rpow_nonneg (hu.nn _ hs.1 _) _)

lemma Mild.standard (hu : Mild a Q u) (ht : 0 < t) (x) :
    u t x = Q t x - ∫ s in Ioc 0 t, P (t-s) (fun y => u s y ^ a) x := by
  rw [hu.eqn _ ht]
  simp only [J,back,reaction,P,integral_neg,sub_eq_add_neg]

lemma Within.bb (hu : Within Q u) (hQ : Free Q) (ht : 0 < t) : BB (u t) := by
  obtain ⟨C,_,hc⟩ := hQ.growth
  exact BB.of_nonneg (slice hu.meas t) (hu.nn _ ht)
    (fun x => (hu.le t ht x).trans (hc t ht x))

lemma exists_cap (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) : ∃ c, Cap a Q c := by
  obtain ⟨C,hC,h⟩ := hQ.growth
  have ha' := zero_lt_one.trans ha.1
  refine ⟨a*(1+C),ha,hQ,by positivity,fun t ht x => ?_⟩
  rw [k,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha'.le
  rcases le_total (Q t x) 1 with hx|hx
  · exact (rpow_le_one (hQ.nonneg t ht x) hx (by linarith [ha.1])).trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (size_ge _))
  · apply (rpow_le_rpow_of_exponent_le hx (show a-1 ≤ 1 by linarith [ha.2])).trans
    rw [rpow_one]
    exact (h t ht x).trans (mul_le_mul_of_nonneg_right (by linarith) (size_pos _).le)

lemma pow_mono_residual {x y b : ℝ} (ha : 1 < a) (hx : 0 ≤ x) (hy : x ≤ y)
    (hb : a*y^(a-1) ≤ b) : b*x - x^a ≤ b*y-y^a := by
  have h : Continuous (fun z : ℝ => b*z-z^a) :=
    (continuous_const.mul continuous_id').sub (continuous_id'.rpow_const
      (fun _ => .inr (by linarith)))
  refine inc_of_hasDeriv hy h.continuousOn ?_
  intro z hz
  have hz0 := hx.trans_lt hz.1
  have hd := (hasDerivAt_id' z).rpow_const (p := a) (.inl hz0.ne')
  refine ⟨_,((hasDerivAt_id' z).const_mul b).sub hd,?_⟩
  have he := mul_le_mul_of_nonneg_left (rpow_le_rpow hz0.le hz.2.le
    (show 0 ≤ a-1 by linarith)) (zero_lt_one.trans ha).le
  simpa only [mul_one,one_mul,sub_nonneg,mul_comm,mul_left_comm] using he.trans hb

namespace Cap
variable (H : Cap a Q c)
include H

lemma mono (hr : Free R) (h : ∀ t > 0, ∀ x, R t x ≤ Q t x) : Cap a R c := by
  refine ⟨H.expnt,hr,H.pos,fun t ht x => ?_⟩
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (hr.nonneg _ ht x) (h t ht x)
    (sub_nonneg.mpr H.expnt.1.le)) (zero_lt_one.trans H.expnt.1).le).trans (H.cap _ ht x)

lemma rate (hu : Within Q u) (ht : 0 < t) (x : ℝ) :
    a * u t x ^ (a-1) ≤ k c t :=
  (mul_le_mul_of_nonneg_left (rpow_le_rpow (hu.nn _ ht x) (hu.le _ ht x)
    (sub_nonneg.mpr H.expnt.1.le)) (zero_lt_one.trans H.expnt.1).le).trans (H.cap _ ht x)

lemma pow (hu : Within Q u) (ht : 0 < t) (x : ℝ) :
    u t x ^ a ≤ k c t * u t x := by
  have h := pow_mono_residual H.expnt.1 le_rfl (hu.nn _ ht x) (H.rate hu ht x)
  rw [zero_rpow (zero_lt_one.trans H.expnt.1).ne',mul_zero,sub_zero] at h
  linarith

lemma negative (hu : Within Q u) : Control (reaction a u) Q (k c) := by
  refine ⟨(hu.meas.pow_const a).neg,fun t ht x => ?_⟩
  rw [reaction,abs_neg,abs_of_nonneg (rpow_nonneg (hu.nn t ht x) _)]
  exact (H.pow hu ht x).trans (mul_le_mul_of_nonneg_left (hu.le _ ht _) ((k_rate H.pos).nn _ ht))

lemma tilted_nn (hu : Within Q u) (ht : 0 < t) (x : ℝ) : 0 ≤ tilted a c u t x :=
  mul_nonneg (E_pos _ _).le (sub_nonneg.mpr (H.pow hu ht x))

lemma tilted_bound (hu : Within Q u) : Control (tilted a c u) Q (fun t => E c t*k c t) := by
  refine ⟨((E_cont c).measurable.comp measurable_fst).mul
    ((((k_rate H.pos).meas.comp measurable_fst).mul hu.meas).sub (hu.meas.pow_const _)),?_⟩
  intro t ht x
  rw [abs_of_nonneg (H.tilted_nn hu ht _),tilted,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (E_pos _ _).le
  exact (sub_le_self _ (rpow_nonneg (hu.nn _ ht _) _)).trans
    (mul_le_mul_of_nonneg_left (hu.le _ ht _) ((k_rate H.pos).nn _ ht))

lemma tilted_le (hu : Within Q u) (hv : Within Q v) (ht : 0 < t) (x : ℝ)
    (h : u t x ≤ v t x) : tilted a c u t x ≤ tilted a c v t x :=
  mul_le_mul_of_nonneg_left (pow_mono_residual H.expnt.1 (hu.nn _ ht x) h (H.rate hv ht x))
    (E_pos _ _).le

end Cap
end StableHeat.Heat
