import checks.Variation
import StableHeat.Transform.Bias

/-! Formula (3.7) for an arbitrary bounded, continuous nonnegative
background. Here obs denotes μₓ, Z is its exponential and pulse is L.
The probability on the left is a normalized weighted probability. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ}

open SPDE Poisson
variable {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma Input.obs_limit (H : Input a L f) (ht : 0 < t) (μ : State) (x : ℝ) :
    Tendsto (fun n => obs μ x (diff a L (mesh n) f t)) atTop (𝓝 (obs μ x (B a L f t))) := by
  apply eval_limit μ (B := Form.Z/√t)
    (fun n => (center_data (H.diffdata (mesh_pos n) ht) x).meas)
  · intro n y
    have hb := H.diff_bounds (mesh_pos n) ht (y-x)
    rw [center,abs_of_nonneg hb.1]
    exact hb.2.trans (K_bound ht (y-x))
  · intro y
    exact H.diff_mesh t (y-x)

theorem tilt_amount (S : Solution N μ X u) (hd : DensityPoint P X u t x)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hc : Continuous f) (hε : 0 < ε) :
    amount P a ε u X t x f =
      Z μ x (Y a (pulse a ε) f t) * pulse a ε * obs μ x (B a (pulse a ε) f t) := by
  have H : Input a (pulse a ε) f := ⟨ha,(pulse_pos a hε).le,hf⟩
  have h := (H.obs_limit hd.1 μ x).const_mul (Z μ x (Y a (pulse a ε) f t) * pulse a ε)
  refine tendsto_nhds_unique (score_lim S hd ha hf hc hε) (h.congr' ?_)
  filter_upwards with n
  unfold score flow
  rw [obs_scale,← pulse_eq a hε]
  ring

theorem Spot.tilt_formula (H : Spot N μ X u ε t x) (hf : Data f) (hc : Continuous f) :
    let L := pulse a ε
    (total P a ε u t x = exp (-obs μ x (Y a L zero t)) * L * obs μ x (B a L zero t)) ∧
    0 < obs μ x (B a L zero t) ∧
    (∫ w, variableZ X t x f w ∂biased P a ε u t x) =
      exp (-obs μ x (fun y => Y a L f t y - Y a L zero t y)) *
      (obs μ x (B a L f t) / obs μ x (B a L zero t)) := by
  let L := pulse a ε
  have hl := pulse_pos a H.he.1
  have H₁ : Input a L f := ⟨H.ha,hl.le,hf⟩
  have H₀ : Input a L zero := ⟨H.ha,hl.le,data_zero⟩
  have ht := H.hd.1
  have he := tilt_amount H.S H.hd H.ha data_zero continuous_const H.he.1
  rw [amount_zero] at he
  have hm : 0 < obs μ x (B a L zero t) :=
    pos_of_mul_pos_right (H.pos.trans_eq he) (mul_pos (exp_pos _) hl).le
  refine ⟨he,hm,?_⟩
  rw [H.Z_expect,he,tilt_amount H.S H.hd H.ha hf hc H.he.1,
    obs_sub μ x (H₁.evolved ht) (H₀.evolved ht),neg_sub,exp_sub,Z,Z,exp_neg,exp_neg]
  dsimp only [L] at hm ⊢
  field_simp

end StableHeat.Mix
#print axioms StableHeat.Mix.tilt_amount
#print axioms StableHeat.Mix.Spot.tilt_formula
