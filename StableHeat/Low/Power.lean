import StableHeat.Low.Sharp

/-! Integrating the crude bound down to zero. The same calculation
will control the error terms in the absorption argument. -/
noncomputable section
namespace StableHeat.Jump
open Real Set Filter Topology MeasureTheory SPDE Bands
variable {a H L b r : ℝ}
def drain (a : ℝ) := (1-a)/2+1
lemma drain_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < drain a := by
  unfold drain; linarith [ha.2]
lemma heatPow_int (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 ≤ H) :
    IntegrableOn (heatPow a) (Ioc 0 H) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hH).mp
    (intervalIntegral.intervalIntegrable_rpow' (by linarith [ha.2] : -1 < (1-a)/2))
lemma heatPow_total (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 ≤ H) :
    (∫ h in Ioc 0 H, heatPow a h) = H^drain a/drain a :=
  Levy.power_Ioc (by linarith [ha.2]) hH

lemma drain_scale (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H) :
    (H^γ a)^sourceExp a * H^drain a = H^Lambda a := by
  rw [← rpow_mul hH.le,← rpow_add hH]
  apply congrArg (HPow.hPow H)
  unfold sourceExp drain Qr
  linarith only [(scaling_identities (l := Lambda a) ha).2.1]

lemma Lambda_le (hl : 1 ≤ Lambda a) (hH : 0 < H) (h₁ : H ≤ 1) : H^Lambda a ≤ H :=
  (rpow_le_rpow_of_exponent_ge hH h₁ hl).trans_eq (rpow_one _)

namespace Tune

def atH (a : ℝ) (hL : 1 ≤ L) (H : ℝ) : Tune :=
  ⟨if 0 < H then H^γ a else 1,L,by split <;> positivity,hL⟩
lemma atH_δ (a) (hL : 1 ≤ L) (hH : 0 < H) : (atH a hL H).δ = H^γ a := ite_eq_left hH
@[simp] lemma atH_L (a) (hL : 1 ≤ L) (H) : (atH a hL H).L = L := rfl
lemma atH_unit (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) (hr : r ∈ Ioc 0 H) :
    r^γ a ≤ (atH a hL H).δ := by
  rw [atH_δ _ _ (hr.1.trans_le hr.2)]
  exact rpow_le_rpow hr.1.le hr.2 (gamma_pos ha).le

lemma atH_rate (ha : a ∈ Ioo (1:ℝ) 2) (hL : 1 ≤ L) (hH : 0 < H) (hb : 0 < b) :
    (atH a hL H).δ^sourceExp a*(b*H)^drain a = b^drain a * H^Lambda a := by
  rw [atH_δ _ _ hH,mul_rpow hb.le hH.le,mul_left_comm,drain_scale ha hH]

lemma crude_constant (q : Tune) (a h C : ℝ) :
    Both.cap a*heatPow a h*(2*q.L)^(a-1)*(C*q.B^(2-a+Qr a)) =
      Both.cap a*2^(a-1)*C*q.L^(1+Qr a)*q.δ^sourceExp a*heatPow a h := by
  rw [B,mul_rpow (by norm_num : (0:ℝ) ≤ 2) q.L_pos.le,mul_rpow q.L_pos.le q.dp.le,
    show 1+Qr a = (a-1)+(2-a+Qr a) by ring,rpow_add q.L_pos (a-1),
    show 2-a+Qr a = sourceExp a by unfold sourceExp; ring]
  ring

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State} {τ : ℝ}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

lemma R_budget (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ q : Tune, ∀ h > 0, h^γ a ≤ q.B →
    Budget (zone θ P τ T) (q.Rₛ a h u v)
      (C*q.L^(1+Qr a)*q.δ^sourceExp a*heatPow a h) := by
  obtain ⟨C,hC,hc⟩ := low_zone θ T hx hy ha hτ (sub_pos.mpr ha.2)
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
