import StableHeat.Both.Energy

/-! Suppression at small lower mass and a decomposition at a relative
density threshold. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Heat Geometric Jump
variable {a η C : ℝ} {f g : ℝ → ℝ}

lemma energy_minor (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    (∫ y, energy a f g y) ≤ 4*cap a*minor f g := by
  have hc := cap_pos a
  by_cases hm : sum f g ≤ 4*minor f g
  · exact (energy_total ha hf hg).trans
      ((mul_le_mul_of_nonneg_left hm hc.le).trans_eq (by ring))
  suffices he : (∫ y, energy a f g y) ≤ cap a*minor f g by
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith) (min_nn hf hg))
  unfold sum minor at hm
  unfold minor
  rcases le_total (bar f) (bar g) with h|h
  · rw [min_eq_left h] at hm ⊢
    apply energy_side ha hf hg hf
    intro y hy
    unfold keep difference sum at hy
    have h₁ := bar_nn hf
    have h₂ := bar_nn hg
    have h₃ := hg.nn y
    have hx : bar f-bar g < 0 := by linarith
    rw [abs_of_neg hx] at hy
    have hd := hy.resolve_left (by linarith)
    have hfg : 0 ≤ f y-g y := nonneg_of_mul_nonpos_right hd hx
    rw [abs_of_nonneg hfg]; linarith
  · rw [min_eq_right h] at hm ⊢
    apply energy_side ha hf hg hg
    intro y hy
    unfold keep difference sum at hy
    have h₁ := bar_nn hf
    have h₂ := bar_nn hg
    have h₃ := hf.nn y
    have hx : 0 < bar f-bar g := by linarith
    rw [abs_of_pos hx] at hy
    have hd := hy.resolve_left (by linarith)
    have hfg : f y-g y ≤ 0 := nonpos_of_mul_nonpos_right hd hx
    rw [abs_of_nonpos hfg]; linarith

lemma Wj_minor (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g) :
    Wj a f g ≤ 4*cap a*minor f g^(2-a) := by
  have hm := min_nn hf hg
  rw [Wj]
  refine (mul_le_mul_of_nonneg_left (energy_minor ha.1 hf hg)
    (rpow_nonneg (sum_nn hf hg) _)).trans ?_
  rcases hm.eq_or_lt with h|h
  · rw [← h,mul_zero,mul_zero]; exact mul_nonneg (by have := cap_pos a; positivity)
      (rpow_nonneg le_rfl _)
  have he := rpow_le_rpow_of_nonpos h (min_le hf hg) (sub_nonpos.mpr ha.1.le)
  refine (mul_le_mul_of_nonneg_right he (mul_nonneg (by have := cap_pos a; positivity) hm)).trans_eq ?_
  rw [show 2-a = 1-a+1 by ring,rpow_add_one h.ne']
  ring

lemma near_far (ha : 1 < a) (hf : Slice f) (hg : Slice g) (he : 0 ≤ η) :
    (∫ y, energy a f g y) ≤ η*(cap a*sum f g) + ∫ y, far a η f g y := by
  have hi := (density_budget ha hf hg).scale he
  have hj := far_budget ha hf hg η
  refine (integral_mono_of_nonneg (ae_of_all _ (energy_nn _ _ _)) (hi.int.add hj.int)
    (ae_of_all _ fun y => ?_)).trans ?_
  · simp only [Pi.add_apply]
    by_cases hd : η*(f y+g y) ≤ |f y-g y|
    · exact (energy_le ha hf hg y).trans (le_add_of_nonneg_of_le
        (mul_nonneg he (density_nn _ hf hg _)) (by rw [far,ite_eq_left hd]; exact le_rfl))
    · apply le_add_of_le_of_nonneg _ (far_nn _ _ hf hg _)
      unfold energy
      split
      · rw [density,mul_left_comm η]
        exact mul_le_mul_of_nonneg_left ((coeff_le ha (hf.nn _) (hg.nn _)).trans
          (not_le.mp hd).le) (rpow_nonneg (K1_pos y).le _)
      · exact mul_nonneg he (density_nn _ hf hg _)
  · rw [integral_add' hi.int hj.int]
    exact add_le_add hi.le le_rfl

lemma Wj_bound (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g)
    (he : 0 ≤ η) {b} (hb : 0 < b) (hm : b ≤ sum f g) :
    Wj a f g ≤ η*cap a*sum f g^(2-a) + b^(1-a) * ∫ y, far a η f g y := by
  have hp := hb.trans_le hm
  refine (mul_le_mul_of_nonneg_left (near_far ha.1 hf hg he)
    (rpow_nonneg hp.le (1-a))).trans ?_
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hb hm (sub_nonpos.mpr ha.1.le)) (integral_nonneg (far_nn _ _ hf hg)))
  rw [show 2-a = 1-a+1 by ring,rpow_add_one hp.ne']
  ring

end StableHeat.Both
