import StableHeat.Transform.Quotient
import StableHeat.Relate.Rank

/-! An exact limiting formula for the weighted expectation. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def score (μ : State) (a ε δ t x : ℝ) (f : ℝ → ℝ) :=
  Z μ x (Y a (pulse a ε) f t) * obs μ x (flow a ε δ f t)

lemma pulse_eq (a) (hε : 0 < ε) :
    ε^ρ a (Lambda a) * ε^(-Lambda a) = pulse a ε := by
  rw [← rpow_add hε,pulse,show ρ a (Lambda a) + -Lambda a = -γ a by unfold ρ γ; ring]

lemma Hit.flowdata (H : Hit a ε δ) (hf : Data f) (ht : 0 < t) :
    Data (flow a ε δ f t) :=
  ⟨(H.killed hf ht le_rfl).seg.bb _ (by simp),H.nn hf ht⟩

lemma Input.diffdata (H : Input a L f) (hd : 0 < δ) (ht : 0 < t) :
    Data (diff a L δ f t) :=
  ⟨(H.killed hd ht le_rfl).seg.bb _ (by simp),fun y => (H.diff_bounds hd ht y).1⟩

lemma Input.formula (H : Input a L f) (hd : 0 < δ) (ht : 0 < t) (μ : State) (x) :
    (Z μ x (Y a L f t)-Z μ x (Y a (L+δ) f t))/δ =
      Z μ x (Y a L f t) * factor δ (obs μ x (diff a L δ f t)) := by
  have he : obs μ x (diff a L δ f t) =
      δ⁻¹ * (obs μ x (Y a (L+δ) f t) - obs μ x (Y a L f t)) := by
    unfold diff
    rw [obs_scale,obs_sub μ x ((H.bump hd.le).evolved ht) (H.evolved ht)]
  rw [factor,he,mul_inv_cancel_left₀ hd.ne',Z,Z,← mul_div_assoc,mul_sub,mul_one,← exp_add,
    show -obs μ x (Y a L f t) + -(obs μ x (Y a (L+δ) f t) - obs μ x (Y a L f t)) =
      -obs μ x (Y a (L+δ) f t) by ring]

lemma score_lim (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hc : Continuous f) (hε : 0 < ε) :
    Tendsto (fun n => ε^ρ a (Lambda a) * score μ a ε (mesh n) t x f)
      atTop (𝓝 (amount P a ε u X t x f)) := by
  let L := pulse a ε
  have hL : 0 < L := pulse_pos a hε
  have H : Input a L f := ⟨ha,hL.le,hf⟩
  let A := fun n => ∫ ω, approxZ L (mesh n) u X t x f ω ∂P
  have he : Tendsto A atTop (𝓝 (amount P a ε u X t x f)) := approx_lim S hd.1.le hf x hε
  let B := Form.Z/√t*mass μ
  let z := fun n => obs μ x (diff a L (mesh n) f t)
  let E := Z μ x (Y a L f t)
  have hE : 0 < E := exp_pos _
  have hq := (mesh_limit.mono_right nhdsWithin_le_nhds).mul_const (L*E*B^2)
  rw [zero_mul] at hq
  have hh := he.add hq
  rw [add_zero] at hh
  have hb (n) : z n ∈ Icc 0 B := by
    have hb := H.diffdata (mesh_pos n) hd.1
    refine ⟨obs_nn _ _ hb,(le_abs_self _).trans (obs_bound μ x (fun y => ?_))⟩
    rw [abs_of_nonneg (hb.nn y)]
    exact (H.diff_bounds (mesh_pos n) hd.1 _).2.trans (K_bound hd.1 y)
  have hs (n) : ε^ρ a (Lambda a) * score μ a ε (mesh n) t x f = L*E*z n := by
    change ε^ρ a (Lambda a) * (E * obs μ x
      (fun y => ε^(-Lambda a) * diff a L (mesh n) f t y)) = _
    rw [obs_scale,← mul_assoc,← mul_assoc,mul_right_comm _ E,pulse_eq a hε]
  have heq (n) : A n = L*E*factor (mesh n) (z n) := by
    unfold A
    rw [approx_eq S hd H hc (mesh_pos n),H.formula (mesh_pos n) hd.1,← mul_assoc]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le he hh
  · intro n
    dsimp only
    rw [heq,hs]
    exact mul_le_mul_of_nonneg_left (factor_bd (mesh_pos n) (hb n).1).1.2 (mul_pos hL hE).le
  · intro n
    change _ ≤ A n + mesh n * (L*E*B^2)
    dsimp only
    rw [heq,hs]
    have h := (factor_bd (mesh_pos n) (hb n).1).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb n).1 (hb n).2 2) (mesh_pos n).le)
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hL hE).le]

lemma eventually_hit (ha : a ∈ Ioo (1:ℝ) 2) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ n in atTop, Hit a ε (mesh n) := by
  filter_upwards [(mesh_limit.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (pulse_pos a hε.1))] with n hn
  exact ⟨ha,hε,mesh_pos n,(show mesh n < pulse a ε from hn).le⟩

end StableHeat.Mix
