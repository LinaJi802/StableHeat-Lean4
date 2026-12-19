import StableHeat.Jump.Total

/-! Averaged error at the cutoff. The constant in the estimate depends
on the two solutions and the observation window, and is uniform over
the width and aspect ratio of the smoothing. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a h τ T z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M₀ : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

def tailExp (a : ℝ) := 1+Qr a-a
def sourceExp (a : ℝ) := 2+Qr a-a
lemma tail_neg (ha : a ∈ Ioo (1:ℝ) 2) : tailExp a < 0 := by unfold tailExp; linarith [Q_lt ha]
lemma source_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < sourceExp a := by
  unfold sourceExp; linarith [Q_pos ha,ha.2]

namespace Tune
variable (q : Tune)

def scale (a : ℝ) := q.δ^sourceExp a * q.L^tailExp a
def bias (a h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  512*Both.cap a*heatPow a h*(2*q.L⁻¹*(low (2-a) q.B (Aₛ u v h w) +
    q.B*high (1-a) q.B (Aₛ u v h w)))

lemma scale_pos (a) : 0 < q.scale a :=
  mul_pos (rpow_pos_of_pos q.dp _) (rpow_pos_of_pos q.L_pos _)
lemma scale_B (a) : q.L⁻¹*q.B^sourceExp a = q.scale a := by
  rw [B,mul_rpow q.L_pos.le q.dp.le,← mul_assoc,scale,mul_comm (q.δ^sourceExp a),
    ← div_eq_inv_mul,← rpow_sub_one q.L_pos.ne',
    show sourceExp a-1=tailExp a by unfold sourceExp tailExp; ring]

lemma error_algebra (a h B C : ℝ) :
    512*Both.cap a*heatPow a h*(2*q.L⁻¹*(B*q.B^(2-a+Qr a)+q.B*(C*q.B^(1+Qr a-a)))) =
      (1024*Both.cap a*(B+C))*heatPow a h*q.scale a := by
  rw [← q.scale_B,show 2-a+Qr a = sourceExp a by unfold sourceExp; ring,
    show q.B*(C*q.B^(1+Qr a-a)) = C*q.B^sourceExp a by
      rw [mul_left_comm,mul_comm q.B,← rpow_add_one q.B_pos.ne',
        show 1+Qr a-a+1=sourceExp a by unfold sourceExp; ring]]
  ring

lemma bias_int (θ : Measure ℝ) [IsFiniteMeasure θ] (hu : Predictable ℱ u) (hv : Predictable ℱ v)
    (ha : a ∈ Ioo (1:ℝ) 2) (h τ T : ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    Integrable (q.bias a h u v) (zone θ P τ T) := by
  have hm : Measurable (Aₛ u v h) := mA hu hv measurable_id' measurable_const
  exact (((low_int hm (sub_nonneg.mpr ha.2.le) q.B_pos.le).add
    ((high_int hm (sub_nonpos.mpr ha.1.le) q.B_pos).const_mul q.B)).const_mul (2*q.L⁻¹)).const_mul _

variable (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma bias_budget (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.B →
    Budget (zone θ P τ T) (q.bias a h u v) (C*heatPow a h*q.scale a) := by
  obtain ⟨B,hB,hb⟩ := low_zone θ T hx hy ha hτ (sub_pos.mpr ha.2)
  obtain ⟨C,hC,hc⟩ := high_zone θ T hx hy ha hτ
  have hp := Both.cap_pos a
  refine ⟨1024*Both.cap a*(B+C),by positivity,fun t h hh ht => ?_⟩
  have hl := t.L_pos
  have hg := heatPow_pos a hh
  exact ((((hb h hh _ ht).add ((hc h hh _ ht).scale t.B_pos.le)).scale
    (by positivity : 0 ≤ 2*t.L⁻¹)).scale (by positivity : 0 ≤ 512*Both.cap a*heatPow a h)).bigger
    (t.error_algebra _ _ _ _).le

lemma J_le_ae (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    ∀ᵐ w ∂zone θ P τ T, 0 ≤ q.Jₛ a h u v w ∧ 0 ≤ q.Sₛ a h u v w ∧
      q.Jₛ a h u v w ≤ 512*q.Sₛ a h u v w + q.bias a h u v w := by
  filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hu hv
  exact ⟨q.J_nn a hh hu.slice hv.slice w.1,q.S_nn a hh hu.slice hv.slice w.1,
    q.simplified ha hh hu.slice hv.slice w.1⟩

lemma J_int (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) :
    Integrable (q.Jₛ a h u v) (zone θ P τ T) := by
  refine (((q.S_int θ hx hy ha hτ hh T).const_mul 512).add
    (q.bias_int θ hx.predictable hy.predictable ha h τ T P)).mono'
      (q.mJₛ a hx.predictable hy.predictable measurable_id' measurable_const).aestronglyMeasurable ?_
  filter_upwards [q.J_le_ae θ T hx hy ha hτ hh] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact hw.2.2

theorem comp_average (hx : Solution M₀ μ X u) (hy : Solution M₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.δ →
    (∫ w, q.Jₛ a h u v w ∂zone θ P τ T) ≤
      512*(∫ w, q.Sₛ a h u v w ∂zone θ P τ T) + C*heatPow a h*q.scale a := by
  obtain ⟨C,hC,hc⟩ := bias_budget θ T hx hy ha hτ
  refine ⟨C,hC,fun t h hh ht => ?_⟩
  have hi := hc t h hh (ht.trans t.dB)
  have hs := (t.S_int θ hx hy ha hτ.le hh T).const_mul 512
  refine (integral_mono_ae (t.J_int θ T hx hy ha hτ.le hh) (hs.add hi.int)
    ((t.J_le_ae θ T hx hy ha hτ.le hh).mono fun _ hw => hw.2.2)).trans ?_
  rw [integral_add' hs hi.int,integral_const_mul]
  exact add_le_add le_rfl hi.le

end Tune
end StableHeat.Jump
