import StableHeat.Low.Comparable

/-! The limit in Lemma 2.12. The estimate uses only absolute continuity
of the logarithmic integral, including at the critical exponent. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands Geometric
variable {a τ H L b h ε C B : ℝ} {d f : ℝ → ℝ}

lemma primitive_zero (hd : IntegrableOn d (Ioc 0 1)) :
    Tendsto (fun H => ∫ h in Ioc 0 H, d h) (𝓝[>] 0) (𝓝 0) := by
  have hi := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hd) 0 (left_mem_Icc.mpr zero_le_one)
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝[Icc 0 1] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).mono fun _ h => Ioc_subset_Icc_self h⟩
  simpa using hi.tendsto.comp ht

lemma split_budget (hH : H ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (hε : 0 < ε)
    (hC : 0 < C) (hd : IntegrableOn d (Ioc 0 1)) (hn : ∀ h, 0 ≤ d h)
    (hi : IntegrableOn f (Ioc 0 H))
    (hs : (∫ h in Ioc 0 (b*H), f h) ≤ B*H)
    (ht : ∀ᵐ h ∂volume.restrict (Ioc (b*H) H), f h ≤ ε+C*H*d h) :
    (∫ h in Ioc 0 H, f h)/H ≤ B+ε+C*(∫ h in Ioc 0 H, d h) := by
  have hp := mul_pos hb.1 hH.1
  have he := mul_le_of_le_one_left hH.1.le hb.2
  have hu := Ioc_subset_Ioc hp.le (le_refl H)
  have hj := hd.mono_set (Ioc_subset_Ioc_right hH.2)
  have hk : IntegrableOn (fun h => ε+C*H*d h) (Ioc 0 H) :=
    (integrable_const _).add (hj.const_mul _)
  have hl := integral_mono_ae (hi.mono_set hu) (hk.mono_set hu) ht
  have hw := hl.trans (setIntegral_mono_set hk (ae_of_all _ fun x =>
    add_nonneg hε.le (mul_nonneg (mul_pos hC hH.1).le (hn x))) (Eventually.of_forall hu))
  rw [integral_add (integrable_const _) (hj.const_mul _),integral_const_mul,
    setIntegral_const,volume_real_Ioc,sub_zero,max_eq_left hH.1.le,smul_eq_mul] at hw
  rw [div_le_iff₀ hH.1]
  conv_lhs =>
    rw [← Ioc_union_Ioc_eq_Ioc hp.le he,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
      measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right he)) (hi.mono_set hu)]
  exact (add_le_add hs hw).trans_eq (by ring)

namespace Tune
variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

theorem low_limit (θ : Measure ℝ) [IsFiniteMeasure θ] (T)
    (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L) :
    Tendsto (fun H => (∫ h in Ioc 0 H, window θ T P τ a hL u v H h)/H) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := small_time θ T hx hy ha hτ hl hL
  obtain ⟨E⟩ := Lambda_ground ha
  obtain ⟨d,hi,hd,hI⟩ := log_density θ T hx hy ha E hτ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun b : ℝ => B*b^drain a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := B)).mul
      ((tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (drain_pos ha))
  have hp : 0 < ε/3 := by positivity
  obtain ⟨b,he,hm⟩ := ((show ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioc 0 1 from
    Ioc_mem_nhdsGT zero_lt_one).and (ht.eventually (gt_mem_nhds hp))).exists
  obtain ⟨C,hC,hc⟩ := comparable θ T hx hy ha hτ hl hL he hp E hd hI
  have hh : Tendsto (fun H => C*(∫ h in Ioc 0 H, d h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (primitive_zero hi)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    hh.eventually (gt_mem_nhds hp)] with H hH h'
  have hw := hb H hH 1 ⟨zero_lt_one,le_rfl⟩
  rw [one_mul] at hw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (integral_nonneg_of_ae hw.nn) hH.1.le)]
  refine (split_budget hH he hp hC hi hd hw.int (hb H hH b he).le (hc H hH)).trans_lt ?_
  linarith only [hm,h']

theorem low (T) (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L) :
    Tendsto (fun H => (∫ h in Ioc 0 H, window spatialWeight T P τ a hL u v H h)/H)
      (𝓝[>] 0) (𝓝 0) :=
  low_limit _ T hx hy ha hτ hl hL

end Tune
end StableHeat.Jump
