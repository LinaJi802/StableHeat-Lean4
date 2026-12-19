import checks.LowerSeriesChain
import checks.UpperSeriesChain
import StableHeat.Bands.Windows
import StableHeat.Bands.Bounds
import StableHeat.Bands.Zone
import StableHeat.High.Inputs

/-! Heat windows, upper and lower layers and nearby densities from the comparison estimates. -/
noncomputable section

namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE
variable {a h s τ b c C Q d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

theorem lower_moment_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hd : 0 < d) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      (∫ ω, low d b (amount X Y s h x ω) ∂P) ≤ C*b^(d+Qr a) := by
  obtain ⟨K,hK,hk⟩ := Manuscript.Details.low_series_bound hx hy ha hτ hd
  have hf : 0 < Manuscript.Details.lowFactor (Qr a) d :=
    lt_max_of_lt_right (factor_pos
      (rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (half_pos hd)))
  refine ⟨_,mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hK) hf,?_⟩
  intro s hs h hh b hb x
  obtain ⟨_,_,hi,hj,h₁,h₂⟩ := hk s hs h hh b hb x
  refine le_trans (le_of_eq ?_) (((hi.trans hj).trans h₁).trans h₂)
  have hm : Measurable (amount X Y s h x) :=
    (heat_meas hx (hτ.le.trans hs) hh x).add (heat_meas hy (hτ.le.trans hs) hh x)
  rw [← integral_indicator (measurableSet_le hm measurable_const)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases ht : amount X Y s h x w ≤ b
  · rw [indicator_of_mem ht,low_eq hd (amount_nn _ _ _ hh _ w) ht]
  rw [indicator_of_notMem ht,low,ite_eq_right (fun H => ht H.2)]

theorem upper_moment_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      (∫ ω, high (1-a) b (amount X Y s h x ω) ∂P) ≤ C*b^(1+Qr a-a) := by
  obtain ⟨he,K,hK,hk⟩ := Manuscript.Details.high_series_bound hx hy ha hτ
  have hf := factor_pos (rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) he)
  refine ⟨_,mul_pos hK hf,?_⟩
  intro s hs h hh b hb x
  obtain ⟨_,_,hi,hj,h₁⟩ := hk s hs h hh b hb x
  refine le_trans (le_of_eq ?_) ((hi.trans hj).trans_eq h₁)
  have hm : Measurable (amount X Y s h x) :=
    (heat_meas hx (hτ.le.trans hs) hh x).add (heat_meas hy (hτ.le.trans hs) hh x)
  rw [← integral_indicator (measurableSet_lt measurable_const hm)]
  apply integral_congr_ae
  filter_upwards with w
  by_cases ht : b < amount X Y s h x w
  · rw [indicator_of_mem ht,high,ite_eq_left ht]
  rw [indicator_of_notMem ht,high,ite_eq_right ht]

theorem neighbor_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      Integrable (fun ω => below b (amount X Y s h x ω) (amount X Y s (c*h) x ω)) P ∧
      (∫ ω, below b (amount X Y s h x ω) (amount X Y s (c*h) x ω) ∂P) ≤ C*b^(1+Qr a) := by
  obtain ⟨C,hC,hx'⟩ := hx.joint_direct ha hc 0 hτ
  obtain ⟨D,hD,hy'⟩ := hy.joint_direct ha hc 0 hτ
  refine ⟨_,mul_pos (exp_pos 1) (add_pos hC hD),fun s hs h hh b hb x => ?_⟩
  have hm {r : ℝ} (hr : 0 < r) :=
    (heat_meas hx (hτ.le.trans hs) hr x).add (heat_meas hy (hτ.le.trans hs) hr x)
  exact tilt_estimate hc hh ((rpow_pos_of_pos hh _).trans_le hb) x
    (below_meas (hm hh) (hm (mul_pos hc hh)) _) (heat_nn _ _ hh _) (heat_nn _ _ hh _)
    ((hx' s hs h hh b hb x x (by simp)).1 h ⟨hh,le_rfl⟩)
    ((hy' s hs h hh b hb x x (by simp)).1 h ⟨hh,le_rfl⟩)

end StableHeat.Bands

namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE Heat
variable {a h τ b c d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

variable (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

theorem low_zone_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hd : 0 < d) :
    ∃ C > 0, ∀ h > 0, ∀ b ≥ h^γ a,
    Budget (zone θ P τ T) (fun w => low d b (Aₛ u v h w)) (C*b^(d+Qr a)) := by
  obtain ⟨C,hC,hc⟩ := lower_moment_direct hx hy ha hτ hd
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

theorem high_zone_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ h > 0, ∀ b ≥ h^γ a,
    Budget (zone θ P τ T) (fun w => high (1-a) b (Aₛ u v h w)) (C*b^(1+Qr a-a)) := by
  obtain ⟨C,hC,hc⟩ := upper_moment_direct hx hy ha hτ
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

theorem neighbor_zone_direct (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hc : 0 < c) :
    ∃ C > 0, ∀ h > 0, ∀ b ≥ h^γ a,
    Budget (zone θ P τ T) (fun w => below b (Aₛ u v h w) (Aₛ u v (c*h) w)) (C*b^(1+Qr a)) := by
  obtain ⟨C,hC,hk⟩ := neighbor_direct hx hy ha hτ hc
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

namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a τ s h y C D : ℝ} {ℱ : Filtration ℝ m} {N₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

theorem good_at_direct (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∃ D > 0, ∀ᵐ p ∂spacetime, τ ≤ p.1 → GoodAt P X Y u v a C D p.1 p.2 := by
  have h3 : (0:ℝ) < 3 := by norm_num
  obtain ⟨C,hC,hc⟩ := hx.joint_direct ha h3 0 hτ
  obtain ⟨B,hB,hb⟩ := hy.joint_direct ha h3 0 hτ
  obtain ⟨D,hD,hd⟩ := hx.small_density_direct ha hτ
  obtain ⟨R,hR,hr⟩ := hy.small_density_direct ha hτ
  refine ⟨_,mul_pos (exp_pos 1) (add_pos hC hB),_,add_pos hD hR,?_⟩
  filter_upwards [hd,hr,hx.density_point,hy.density_point] with p h₁ h₂ hu hv hs
  have hm : Measurable (w u v p.1 p.2) :=
    (hx.predictable.sample _ _).add (hy.predictable.sample _ _)
  have hk (h : ℝ) (hh : 0 < h) : Measurable (amount X Y p.1 (3*h) p.2) :=
    (heat_meas hx (hτ.le.trans hs) (mul_pos h3 hh) _).add
      (heat_meas hy (hτ.le.trans hs) (mul_pos h3 hh) _)
  refine ⟨hm,fun ω => add_nonneg (hx.nonneg _ _ _) (hy.nonneg _ _ _),fun t ht => ?_,
    fun h hh t ht => ?_,hk⟩
  · rw [add_mul]
    exact (sum_small (f := fun ω => u p.1 ω p.2) (g := fun ω => v p.1 ω p.2)
      (fun _ => hx.nonneg _ _ _) (fun _ => hy.nonneg _ _ _) _).trans
        (add_le_add (h₁ hs t ht) (h₂ hs t ht))
  · have he := tilt_estimate h3 hh ((rpow_pos_of_pos hh _).trans_le ht) p.2
      (below_meas hm (hk _ hh) _) (fun _ => hx.nonneg _ _ _) (fun _ => hy.nonneg _ _ _)
      ((hc _ hs h hh t ht p.2 p.2 (by simp)).2 hu)
      ((hb _ hs h hh t ht p.2 p.2 (by simp)).2 hv)
    exact ⟨ae_of_all _ fun _ => below_nn _ _ (amount_nn _ _ _ (mul_pos h3 hh) _ _),he.1,he.2⟩

lemma good_times_direct (hx : Solution N₀ μ X u) (hy : Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T) :
    ∃ C > 0, ∃ D > 0, ∀ᵐ s ∂volume.restrict (Ioc τ T), ∀ᵐ y,
      GoodAt P X Y u v a C D s y := by
  obtain ⟨C,hC,D,hD,he⟩ := good_at_direct hx hy ha hτ
  have hh := Measure.ae_ae_of_ae_prod he
  refine ⟨C,hC,D,hD,?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioc τ T ⊆ Ioi 0 from
    fun _ h => hτ.trans h.1) hh,ae_restrict_mem measurableSet_Ioc] with s hs ht
  exact hs.mono fun y hy => hy ht.1.le

end StableHeat.Jump

#print axioms StableHeat.Bands.lower_moment_direct
#print axioms StableHeat.Bands.upper_moment_direct
#print axioms StableHeat.Bands.neighbor_direct
#print axioms StableHeat.Bands.low_zone_direct
#print axioms StableHeat.Bands.high_zone_direct
#print axioms StableHeat.Bands.neighbor_zone_direct
#print axioms StableHeat.Jump.good_at_direct
#print axioms StableHeat.Jump.good_times_direct

