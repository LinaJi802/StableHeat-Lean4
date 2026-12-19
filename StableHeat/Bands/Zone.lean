import StableHeat.Bands.Site

/-! Integrated forms of the window estimates. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE Heat
variable {a h τ b c d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

def enlarged (θ : Measure ℝ) (τ T C : ℝ) := area θ τ T*C+1
lemma enlarged_pos (θ τ T) {C} (hC : 0 < C) : 0 < enlarged θ τ T C :=
  add_pos_of_nonneg_of_pos (mul_nonneg (area_nn _ _ _) hC.le) zero_lt_one
lemma enlarged_le (θ τ T C) {y} (hy : 0 ≤ y) :
    area θ τ T * (C*y) ≤ enlarged θ τ T C*y := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hy

variable (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

theorem low_zone (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hd : 0 < d) :
    ∃ C > 0, ∀ h > 0, ∀ b ≥ h^γ a,
    Budget (zone θ P τ T) (fun w => low d b (Aₛ u v h w)) (C*b^(d+Qr a)) := by
  obtain ⟨C,hC,hc⟩ := lower_moment hx hy ha hτ hd
  refine ⟨_,enlarged_pos θ τ T hC,fun h hh b hb => ?_⟩
  have hp := (rpow_pos_of_pos hh _).trans_le hb
  apply Budget.bigger _ (enlarged_le θ τ T C (rpow_nonneg hp.le _))
  refine on_states θ hx hy hτ.le (g := fun s x ω => low d b (amount X Y s h x ω))
    (low_meas (mA hx.predictable hy.predictable measurable_id' measurable_const) _ _)
    (fun _ => low_nn _ _ _) (by positivity) ?_ ?_
  · exact fun s hs x => ⟨ae_of_all _ fun _ => low_nn _ _ _,low_int
      ((heat_meas hx (hτ.le.trans hs) hh x).add (heat_meas hy (hτ.le.trans hs) hh x))
      hd.le hp.le,hc s hs h hh b hb x⟩
  · intro s ω hu hv x
    rw [A_eval hu hv]

theorem high_zone (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ h > 0, ∀ b ≥ h^γ a,
    Budget (zone θ P τ T) (fun w => high (1-a) b (Aₛ u v h w)) (C*b^(1+Qr a-a)) := by
  obtain ⟨C,hC,hc⟩ := upper_moment hx hy ha hτ
  refine ⟨_,enlarged_pos θ τ T hC,fun h hh b hb => ?_⟩
  have hp := (rpow_pos_of_pos hh _).trans_le hb
  apply Budget.bigger _ (enlarged_le θ τ T C (rpow_nonneg hp.le _))
  refine on_states θ hx hy hτ.le (g := fun s x ω => high (1-a) b (amount X Y s h x ω))
    (high_meas (mA hx.predictable hy.predictable measurable_id' measurable_const) _ _)
    (fun _ => high_nn hp.le _ _) (by positivity) ?_ ?_
  · exact fun s hs x => ⟨ae_of_all _ fun _ => high_nn hp.le _ _,high_int
      ((heat_meas hx (hτ.le.trans hs) hh x).add (heat_meas hy (hτ.le.trans hs) hh x))
      (sub_nonpos.mpr ha.1.le) hp,hc s hs h hh b hb x⟩
  · intro s ω hu hv x
    rw [A_eval hu hv]

theorem neighbor_zone (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ C > 0, ∀ h > 0, ∀ b ≥ h^γ a,
    Budget (zone θ P τ T) (fun w => below b (Aₛ u v h w) (Aₛ u v (c*h) w)) (C*b^(1+Qr a)) := by
  obtain ⟨C,hC,hk⟩ := neighbor hx hy ha hτ hc
  refine ⟨_,enlarged_pos θ τ T hC,fun h hh b hb => ?_⟩
  have hp := (rpow_pos_of_pos hh _).trans_le hb
  apply Budget.bigger _ (enlarged_le θ τ T C (rpow_nonneg hp.le _))
  refine on_states θ hx hy hτ.le
    (g := fun s x ω => below b (amount X Y s h x ω) (amount X Y s (c*h) x ω))
    (below_meas (mA hx.predictable hy.predictable measurable_id' measurable_const)
      (mA hx.predictable hy.predictable measurable_id' measurable_const) _)
    (fun _ => below_nn _ _ (Aₛ_nn (mul_pos hc hh) hx.nonneg hy.nonneg _)) (by positivity) ?_ ?_
  · exact fun s hs x => ⟨ae_of_all _ fun _ => below_nn _ _ (amount_nn _ _ _ (mul_pos hc hh) _ _),
      (hk s hs h hh b hb x).1,(hk s hs h hh b hb x).2⟩
  · intro s ω hu hv x
    rw [A_eval hu hv,A_eval hu hv]

end StableHeat.Bands
