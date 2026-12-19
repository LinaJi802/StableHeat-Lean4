import StableHeat.Density.Window
import StableHeat.Density.WideEstimate

/-! The very small averages estimate (u:very-small), Lemma 2.6(ii). -/
noncomputable section
namespace StableHeat.SPDE
open Real Set MeasureTheory Filter Topology Heat Poisson
variable {a τ s h b : ℝ}

def lowSource (a h : ℝ) := (2*h^γ a)⁻¹

lemma low_pos (a : ℝ) (hh : 0 < h) : 0 < lowSource a h := by unfold lowSource; positivity

lemma low_mul (hh : 0 < h) (hle : b ≤ h^γ a) : lowSource a h*b ≤ 1/2 := by
  rw [lowSource,inv_mul_le_iff₀ (by positivity)]
  linarith

lemma low_scale (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) {H} (he : h ≤ H) :
    1/2 ≤ lowSource a h * H^γ a := by
  rw [lowSource,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  linarith only [rpow_le_rpow hh.le he (gamma_pos ha).le]

theorem wide_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a),
    h*logWidth a h b ≤ s → ∀ x z,
    delta a (fun y => lowSource a h*heatTest h x y)
      (fun y => b⁻¹*heatTest h x y) s z ≤ C * smallRate a h b := by
  obtain ⟨M,hM,hm⟩ := delta_estimate ha
  let k := Lambda a+1/2
  have hl := (gamma_pos ha).trans (Lambda_bounds ha).1
  have hk : 0 < k := by unfold k; positivity
  have hp := factor_pos ha
  refine ⟨M*factor a*τ^(-k)*2^ρ a (Lambda a),by positivity,?_⟩
  intro s hs h hh b hb ht x z
  let L := logWidth a h b
  let t := h*L
  let H := t+h
  have hL : 1 ≤ L := width_ge hb.1 hb.2
  have hLp := zero_lt_one.trans_le hL
  have ht' : 0 < t := mul_pos hh hLp
  have hH : 0 < H := add_pos ht' hh
  have h₀ := low_pos a hh
  have hf := (heatTest_data hh x).scale h₀.le
  have hg := (heatTest_data hh x).scale (inv_pos.mpr hb.1).le
  have hle (w) := mul_le_mul_of_nonneg_right (coeff_le hb.1 (low_mul hh hb.2)) ((heatTest_data hh x).nn w)
  have hi := delta_wide_initial ha hf hg hle hh hb.1 hb.2 x (fun _ => rfl)
    (L := L) rfl (t := t) rfl (H := H) rfl
  have hht := le_mul_of_one_le_right hh.le hL
  apply (hm t ht' h hh H rfl _ (low_scale ha hh (le_add_of_nonneg_left ht'.le)) _
    (by positivity : 0 ≤ factor a * L^p a) x _ _ hf hg hle (fun _ => le_rfl) hi s ht z).trans
  have hsη := hs.trans (le_add_of_nonneg_right hh.le)
  have hc := combine_width ha hh hL hH (show H ≤ 2*h*L by unfold H t; linarith)
  calc
    _ ≤ M*(factor a*L^p a)*H^ρ a (Lambda a)*τ^(-k) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hτ hsη (neg_nonpos.mpr hk.le))
        (by positivity)
    _ = M*factor a*τ^(-k)*(L^p a*H^ρ a (Lambda a)) := by ring
    _ ≤ M*factor a*τ^(-k)*(2^ρ a (Lambda a)*smallRate a h b) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

lemma early_small (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ)
    (hh : 0 < h) (hb : 0 < b) (hle : b ≤ h^γ a) (ht : τ ≤ h*logWidth a h b) :
    1 ≤ τ^(-ρ a (Lambda a))*smallRate a h b := by
  have hw := width_ge hb hle
  have hw' := zero_lt_one.trans_le hw
  have hp := (one_lt_p ha).le
  rw [rpow_neg hτ.le,inv_mul_eq_div,one_le_div (rpow_pos_of_pos hτ _)]
  apply (rpow_le_rpow hτ.le ht (rates ha).1.le).trans
  rw [mul_rpow hh.le hw'.le,smallRate]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hw
    (by unfold ρ; linarith)) (rpow_nonneg hh.le _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω} {μ : State}

theorem Solution.very_small (hX : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ∈ Ioc (0:ℝ) (h^γ a), ∀ x,
      P.real {ω | M h x (X s ω) ∈ Ioc (b/2) b} ≤
        C * (h^ρ a (Lambda a) * (1+log (h^γ a/b))^(Lambda a+1/2)) := by
  obtain ⟨C,hC,hc⟩ := wide_estimate ha hτ
  refine ⟨max (C*mass μ/win) (τ^(-ρ a (Lambda a))),
    lt_max_of_lt_right (by positivity),?_⟩
  intro s hs h hh b hb x
  have hp := (smallRate_pos ha hh hb.1 hb.2).le
  rcases le_total (h*logWidth a h b) s with hts | hst
  · have he := hX.window ha (hτ.trans_le hs).le hh hb.1 (low_pos a hh).le
      (low_mul hh hb.2) x (hc s hs h hh b hb hts x)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    rw [div_mul_eq_mul_div,le_div_iff₀ win_pos]
    exact he.trans_eq (by ring)
  · exact (measureReal_le_one).trans ((early_small ha hτ hh hb.1 hb.2 (hs.trans hst)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))

end StableHeat.SPDE
