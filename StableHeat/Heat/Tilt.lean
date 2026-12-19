import StableHeat.Heat.Reaction

/-! Equivalence of the usual and the order-preserving mild equations. -/
noncomputable section
namespace StableHeat.Heat
open Set Real MeasureTheory Filter Topology

variable {Q u : SpaceTime} {a c r t : ℝ}

lemma interval_congr_pos {f g : ℝ → ℝ} (ht : 0 < t)
    (h : ∀ r ∈ Ioc (0:ℝ) t, f r = g r) :
    (∫ s in 0..t, f s) = ∫ s in 0..t, g s := by
  rw [intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le]
  exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => h s hs)

lemma Mild.restart (hu : Mild a Q u) (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q)
    (hr : 0 < r) (hrt : r ≤ t) (x : ℝ) :
    u t x = P (t-r) (u r) x - ∫ s in r..t, P (t-s) (fun y => u s y ^ a) x := by
  obtain ⟨c,H⟩ := exists_cap ha hQ
  rw [hu.eqn.restart hQ (H.negative hu.within) (k_rate H.pos) hr hrt x]
  simp only [back,reaction,P,integral_neg,intervalIntegral.integral_neg,sub_eq_add_neg]

lemma back_weighted (u : SpaceTime) (c t x r) :
    back (weighted c u) t x r = E c r * back u t x r := P_scale _ _ _ _

lemma back_nonlin (u : SpaceTime) (a t x r) :
    back (reaction a u) t x r = - P (t-r) (fun y => u r y ^ a) x := by
  simp only [back,P,reaction,integral_neg]

lemma back_tilt (hu : BB (u r)) (hn : ∀ y, 0 ≤ u r y) (ha : 0 ≤ a) (c t x : ℝ) :
    back (tilted a c u) t x r =
      E c r * (k c r * back u t x r + back (reaction a u) t x r) := by
  rw [back_nonlin,back]
  unfold tilted
  rw [P_scale,P_sub (hu.scale _) (hu.pow ha hn),P_scale,sub_eq_add_neg]
  rfl

namespace Cap
variable (H : Cap a Q c)
include H

lemma tilt (hu : Mild a Q u) : Evolves Q (tilted a c u) (weighted c u) := by
  intro t ht x
  have h := hu.eqn.factor H.free (H.negative hu.within) (k_rate H.pos) (E_factor H.pos) ht x
  rw [E_zero,one_mul] at h
  rw [weighted,h,J_eq _ _ ht.le]
  congr 1
  apply interval_congr_pos ht
  intro r hr
  rw [back_tilt (hu.within.bb H.free hr.1) (hu.nn _ hr.1) (zero_lt_one.trans H.expnt.1).le]
  ring

lemma untilt (hu : Within Q u) (he : Evolves Q (tilted a c u) (weighted c u)) :
    Mild a Q u := by
  refine ⟨hu.meas,hu.nn,fun t ht x => ?_⟩
  have h := he.factor H.free (H.tilted_bound hu) (Ek_rate H.pos) (inv_factor H.pos) ht x
  rw [weighted,inv_mul_cancel_left₀ (E_pos _ _).ne',E_zero,inv_one,one_mul] at h
  rw [h,J_eq _ _ ht.le]
  congr 1
  apply interval_congr_pos ht
  intro r hr
  rw [back_tilt (hu.bb H.free hr.1) (hu.nn _ hr.1) (zero_lt_one.trans H.expnt.1).le,
    back_weighted,inv_mul_cancel_left₀ (E_pos _ _).ne']
  field_simp [(E_pos c r).ne']
  ring

lemma lower (hu : Mild a Q u) (ht : 0 < t) (x : ℝ) : Q t x ≤ E c t * u t x := by
  change Q t x ≤ weighted c u t x
  rw [H.tilt hu t ht x]
  apply le_add_of_nonneg_right
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact P_nonneg (H.tilted_nn hu.within hs.1) _ _

end Cap

lemma Mild.of_standard (a : ℝ) (hm : Measurable (Function.uncurry u))
    (hn : ∀ t > 0, ∀ x, 0 ≤ u t x)
    (he : ∀ t > 0, ∀ x, u t x = Q t x - ∫ s in Ioc 0 t, P (t-s) (fun y => u s y ^ a) x) :
    Mild a Q u := by
  refine ⟨hm,hn,fun t ht x => ?_⟩
  rw [he _ ht]
  simp only [J,back,P,reaction,integral_neg,sub_eq_add_neg]

end StableHeat.Heat
