import StableHeat.Density.Geometry

/-! Uniform estimate of a heat-source difference at and above the natural scale. -/
noncomputable section
namespace StableHeat.SPDE
open Real Set Heat Linear
variable {a c h H t b r x y J ε τ : ℝ}

lemma natural_scale (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hb : h^γ a ≤ b) :
    ∃ r > 0, r^γ a = b ∧ h ≤ r := by
  have hp := gamma_pos ha
  have hb' := (rpow_pos_of_pos hh _).trans_le hb
  refine ⟨b^((γ a)⁻¹),by positivity,?_,?_⟩
  · rw [← rpow_mul hb'.le,inv_mul_cancel₀ hp.ne',rpow_one]
  · have e := rpow_le_rpow (rpow_nonneg hh.le _) hb (inv_pos.mpr hp).le
    rwa [← rpow_mul hh.le,mul_inv_cancel₀ hp.ne',rpow_one] at e

lemma joint_width (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (hr : 0 < r)
    (he : r^γ a = b) (hH : 0 < H) (hb : H ≤ (c+2)*r) :
    H^Lambda a ≤ (c+2)^Lambda a * b^(1+q a (Lambda a)) := by
  have hl := (gamma_pos ha).trans (Lambda_bounds ha).1
  apply (rpow_le_rpow hH.le hb hl.le).trans_eq
  rw [mul_rpow (by positivity) hr.le,← he,← rpow_mul hr.le,(scaling_identities ha).1]

theorem joint_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) (J : ℝ) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ η ∈ Ioc (0:ℝ) h, ∀ b ≥ h^γ a,
      ∀ x y, |x-y| ≤ J*√h → ∀ ε > 0, ∀ z,
      delta a (fun w => b⁻¹*heatTest η y w)
        (fun w => b⁻¹*heatTest η y w + ε*heatTest (c*h) x w) s z ≤ ε*(C*b^(1+q a (Lambda a))) := by
  obtain ⟨M,hM,hm⟩ := delta_estimate ha
  let k := Lambda a + 1/2
  have hl := (gamma_pos ha).trans (Lambda_bounds ha).1
  have hk : 0 < k := by unfold k; positivity
  let A := M*geom J*τ^(-k)
  let B := Form.Z / √τ * τ^(-Lambda a)
  have hA : 0 < A := mul_pos (mul_pos hM (geom_pos J)) (by positivity)
  have hB : 0 < B := mul_pos (div_pos Form.Z_pos (sqrt_pos_of_pos hτ)) (by positivity)
  refine ⟨max A B * (c+2)^Lambda a,by positivity,?_⟩
  intro s hs h hh η hη b hb x y hj ε hε z
  have hb' := (rpow_pos_of_pos hh _).trans_le hb
  have hs' := hτ.trans_le hs
  have hi := hη.1
  have hv := mul_pos hc hh
  obtain ⟨r,hr,he,hhr⟩ := natural_scale ha hh hb
  let t := (c+1)*r
  let H := t+η
  have ht : 0 < t := by unfold t; positivity
  have hH : 0 < H := by unfold H; positivity
  have hrt : r ≤ t := le_mul_of_one_le_left hr.le (by linarith)
  have htH : t ≤ H := le_add_of_nonneg_right hi.le
  have hHt : H ≤ 2*t := by unfold H; linarith [hη.2]
  have hch : c*h ≤ t := by unfold t; nlinarith
  have hw := joint_width ha hc hr he hH (show H ≤ (c+2)*r by
    unfold H t; linarith [hη.2])
  have hf := (heatTest_data hi y).scale (inv_pos.mpr hb').le
  have hg := (heatTest_data hv x).scale hε.le
  have hn := hf.add hg
  have hle (w) := le_add_of_nonneg_right (a := b⁻¹*heatTest η y w) (hg.nn w)
  have hmax : ε*(max A B * H^Lambda a) ≤
      ε*(max A B * (c+2)^Lambda a * b^(1+q a (Lambda a))) := by
    rw [mul_assoc (max A B)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hw (hA.le.trans (le_max_left _ _))) hε.le
  apply le_trans _ hmax
  rcases le_total t s with hts | hst
  · have hL : 1/2 ≤ b⁻¹*H^γ a := by
      rw [inv_mul_eq_div,le_div_iff₀ hb']
      have hi' := rpow_le_rpow hr.le (hrt.trans htH) (gamma_pos ha).le
      linarith only [hi',he,hb']
    have hg' := geom_pos J
    have hi' := joint_initial ha hc hh hε ht (hhr.trans hrt) hch htH hHt hj hf
    have he' := hm t ht η hi H rfl _ hL _ (by positivity : 0 ≤ ε*geom J*H^γ a)
      y _ _ hf hn hle (fun _ => le_rfl) hi' s hts z
    apply he'.trans
    have hsη := hs.trans (le_add_of_nonneg_right hi.le)
    calc
      _ ≤ M*(ε*geom J*H^γ a)*H^ρ a (Lambda a)*τ^(-k) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hτ hsη (neg_nonpos.mpr hk.le))
          (by positivity)
      _ = ε*(A * H^Lambda a) := by
        have eq : H^γ a * H^ρ a (Lambda a) = H^Lambda a := by
          rw [← rpow_add hH,γ,ρ]; congr 1; ring
        unfold A
        rw [← eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) hε.le
  · have hi' := delta_free ha hf hn hle s z
    simp only [add_sub_cancel_left] at hi'
    rw [heatTest_prop hε.le hv hs'.le] at hi'
    have hτH := hs.trans (hst.trans htH)
    have hτv := hs.trans (le_add_of_nonneg_right hv.le)
    have he' : Form.Z/√τ ≤ B * H^Lambda a := by
      have h₀ := rpow_le_rpow hτ.le hτH hl.le
      unfold B
      rw [mul_assoc,rpow_neg hτ.le,inv_mul_eq_div]
      exact le_mul_of_one_le_right (div_pos Form.Z_pos (sqrt_pos_of_pos hτ)).le
        ((one_le_div (rpow_pos_of_pos hτ _)).mpr h₀)
    apply hi'.trans
    exact mul_le_mul_of_nonneg_left (((K_bound (hτ.trans_le hτv) _).trans
      (div_le_div_of_nonneg_left Form.Z_pos.le (sqrt_pos_of_pos hτ)
        (sqrt_le_sqrt hτv))).trans (he'.trans (mul_le_mul_of_nonneg_right
          (le_max_right _ _) (by positivity)))) hε.le

end StableHeat.SPDE
