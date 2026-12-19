import StableHeat.Absorb.Small

/-! Choice of a fixed fraction b and exact integration of the powers
that appear in the residual. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Set Real Filter Topology MeasureTheory SPDE Bands Physical
variable {a H b L C τ T : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma k_mass (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H) (hb : 0 < b) (hL : 1 ≤ L) :
    (∫ h in Ioc 0 (b*H), (atH a hL H).k a h) = price a*b^drain a/drain a := by
  have he : γ a*(1-a) = -drain a := by unfold drain; linarith only [gamma_mul ha.1]
  unfold k
  rw [integral_const_mul,heatPow_total ha (mul_pos hb hH).le,atH_δ _ _ hH,← rpow_mul hH.le,
    he,rpow_neg hH.le,mul_rpow hb.le hH.le]
  have hp := rpow_pos_of_pos hH (drain a)
  field_simp

lemma fixed_fraction (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ b ∈ Ioc (0:ℝ) 1, ∀ H > 0, ∀ {L : ℝ} (hL : 1 ≤ L),
      Budget (volume.restrict (Ioc 0 (b*H))) ((atH a hL H).k a) (1/2) := by
  have hm : Tendsto (fun b : ℝ => price a*b^drain a/drain a) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun b : ℝ => b^drain a) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (drain_pos ha)
    simpa only [mul_zero,zero_div] using (ht.const_mul (price a)).div_const (drain a)
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and
    (hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))).exists
  refine ⟨r,hr,fun H hH L hL => ?_⟩
  exact ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hh => (k_pos _ _ hh.1).le,
    (heatPow_int ha (mul_pos hr.1 hH).le).const_mul _,(k_mass ha hH hr.1 hL).trans_le he.le⟩

lemma power_budget (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L)
    (hH : H ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) :
    Budget (volume.restrict (Ioc 0 H))
      (fun h => C*heatPow a h*(atH a hL H).scale a) (C/drain a*L^tailExp a*H) := by
  have hp := zero_lt_one.trans_le hL
  refine ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hh =>
    mul_nonneg (mul_nonneg hC (heatPow_pos _ hh.1).le) (scale_pos _ _).le,
    ((heatPow_int ha hH.1.le).const_mul _).mul_const _,?_⟩
  rw [integral_mul_const,integral_const_mul,heatPow_total ha hH.1.le,scale,atH_L,atH_δ _ _ hH.1]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left (Lambda_le hl hH.1 hH.2)
    (mul_nonneg (div_nonneg hC (drain_pos ha).le) (rpow_nonneg hp.le _)))
  rw [← drain_scale ha hH.1]
  ring

def tailAvg (T : ℝ) (P : Measure Ω) (τ a : ℝ) (hL : 1 ≤ L) (u v : Density Ω) (H : ℝ) :=
  (∫ h in Ioc 0 H, window spatialWeight T P τ a hL u v H h)/H

lemma residual_budget (T) (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L)
    (hH : H ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) :
    Budget (volume.restrict (Ioc 0 H)) ((atH a hL H).residual C T a P τ u v)
      (unitCap T * (C/drain a*L^tailExp a + 512*tailAvg T P τ a hL u v H)*H) := by
  obtain ⟨B,hB,hb⟩ := small_time spatialWeight T hx hy ha hτ hl hL
  have hi := hb H hH 1 ⟨zero_lt_one,le_rfl⟩
  rw [one_mul] at hi
  have hj : Budget (volume.restrict (Ioc 0 H)) (window spatialWeight T P τ a hL u v H)
      (tailAvg T P τ a hL u v H * H) := by
    refine ⟨hi.nn,hi.int,?_⟩
    rw [tailAvg,div_mul_cancel₀ _ hH.1.ne']
  refine (((power_budget ha hl hL hH hC).add (hj.scale (by norm_num : (0:ℝ) ≤ 512))).scale
    (unitCap_pos T).le).bigger (le_of_eq ?_)
  ring

end StableHeat.Jump.Tune
