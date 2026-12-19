import checks.DensityBands
import StableHeat.Low.Power
import StableHeat.Low.Times
import StableHeat.Absorb.Scale
import StableHeat.Jump.Bias

/-! The small time, bias and residual bounds using the two-point comparison. -/
noncomputable section

namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a H L b r : ℝ}

namespace Tune

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State} {τ : ℝ}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma R_budget_direct (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.B →
    Budget (zone θ P τ T) (q.Rₛ a h u v)
      (C*q.L^(1+Qr a)*q.δ^sourceExp a*heatPow a h) := by
  obtain ⟨C,hC,hc⟩ := low_zone_direct θ T hx hy ha hτ (sub_pos.mpr ha.2)
  have hc₀ := Both.cap_pos a
  refine ⟨Both.cap a*2^(a-1)*C,by positivity,fun q h hh hb => ?_⟩
  have hl := q.L_pos
  have hp := heatPow_pos a hh
  rw [← q.crude_constant]
  apply ((hc _ hh _ hb).scale (by positivity : 0 ≤ Both.cap a*heatPow a h*(2*q.L)^(a-1))).mono
    (q.mRₛ a hx.predictable hy.predictable measurable_id' measurable_const)
  · filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hf hg
    exact q.R_nn _ hh hf.slice hg.slice _
  · filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hf hg
    exact q.R_crude ha hh hf.slice hg.slice _
end Tune
end StableHeat.Jump

namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE Bands Geometric
open scoped ENNReal
variable {a τ H L b h : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma small_time_direct (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ H ∈ Ioc (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) 1,
    Budget (volume.restrict (Ioc 0 (b*H))) (window θ T P τ a hL u v H) (C*b^drain a*H) := by
  obtain ⟨C,hC,hc⟩ := R_budget_direct θ T hx hy ha hτ
  have hd := drain_pos ha
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨C*L^(1+Qr a)/drain a,by positivity,fun r hr b hb => ?_⟩
  have hp := mul_pos hb.1 hr.1
  have he : b*r ≤ r := mul_le_of_le_one_left hr.1.le hb.2
  let t := atH a hL r
  have hm : Budget (volume.restrict (Ioc 0 (b*r))) (heatPow a) ((b*r)^drain a/drain a) :=
    ⟨(ae_restrict_mem measurableSet_Ioc).mono fun _ hw => (heatPow_pos _ hw.1).le,
      heatPow_int ha hp.le,(heatPow_total ha hp.le).le⟩
  have ht := t.dp
  have hw := hm.scale (by positivity : 0 ≤ C*L^(1+Qr a)*t.δ^sourceExp a)
  refine Budget.bigger (b := C*L^(1+Qr a)*t.δ^sourceExp a*((b*r)^drain a/drain a)) ?_ ?_
  · apply hw.mono (mmeanR θ T t P τ a hx.predictable hy.predictable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
      exact t.meanR_nn θ T hx hy hτ.le hx'.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx'
      exact (hc t _ hx'.1 ((atH_unit ha hL ⟨hx'.1,hx'.2.trans he⟩).trans t.dB)).le
  · rw [← mul_div_assoc,mul_assoc (C*L^(1+Qr a)),atH_rate ha hL hr.1 hb.1]
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Lambda_le hl hr.1 hr.2)
      (mul_nonneg (by positivity) (rpow_nonneg hb.1.le _))) hd.le

end StableHeat.Jump.Tune

namespace StableHeat.Jump.Tune
open Set Real Filter Topology MeasureTheory SPDE Bands Physical
variable {a H b L C τ T : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma residual_budget_direct (T) (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hl : 1 ≤ Lambda a) (hL : 1 ≤ L)
    (hH : H ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) :
    Budget (volume.restrict (Ioc 0 H)) ((atH a hL H).residual C T a P τ u v)
      (unitCap T * (C/drain a*L^tailExp a + 512*tailAvg T P τ a hL u v H)*H) := by
  obtain ⟨B,hB,hb⟩ := small_time_direct spatialWeight T hx hy ha hτ hl hL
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

namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a h τ T z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

namespace Tune
variable (q : Tune)

variable (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma bias_budget_direct (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.B →
    Budget (zone θ P τ T) (q.bias a h u v) (C*heatPow a h*q.scale a) := by
  obtain ⟨B,hB,hb⟩ := low_zone_direct θ T hx hy ha hτ (sub_pos.mpr ha.2)
  obtain ⟨C,hC,hc⟩ := high_zone_direct θ T hx hy ha hτ
  have hp := Both.cap_pos a
  refine ⟨1024*Both.cap a*(B+C),by positivity,fun t h hh ht => ?_⟩
  have hl := t.L_pos
  have hg := heatPow_pos a hh
  exact ((((hb h hh _ ht).add ((hc h hh _ ht).scale t.B_pos.le)).scale
    (by positivity : 0 ≤ 2*t.L⁻¹)).scale (by positivity : 0 ≤ 512*Both.cap a*heatPow a h)).bigger
    (t.error_algebra _ _ _ _).le

end Tune
end StableHeat.Jump

#print axioms StableHeat.Jump.Tune.R_budget_direct
#print axioms StableHeat.Jump.Tune.small_time_direct
#print axioms StableHeat.Jump.Tune.residual_budget_direct
#print axioms StableHeat.Jump.Tune.bias_budget_direct

