import checks.DerivativeUnderExpectation

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Smoothing
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}

theorem joint_display (S : Solution N μ X w) (hd : DensityPoint P X w t x)
    (H : Input a L f) (hc : Continuous f) :
    (∫ ω, exp (-(L*w t ω x)-obs (X t ω) x f) ∂P) = exp (-obs μ x (Y a L f t)) := by
  simp_rw [sub_eq_add_neg,exp_add]
  exact lap_joint S hd H hc

theorem differentiate_joint (S : Solution N μ X w) (hd : DensityPoint P X w t x)
    (H : Input a L f) (hc : Continuous f) (hL : 0 < L) :
    (∫ ω, lapDerivative X w t x f L ω ∂P) =
      -(Z μ x (Y a L f t) * obs μ x (B a L f t)) := by
  have h := laplace_derivative S hd.1.le H.hf hL x
  have hr := (H.obs_derivative hL hd.1 μ x).neg.exp
  have he : (fun b => ∫ ω, lapWith X w t x f b ω ∂P) =ᶠ[𝓝 L]
      fun b => Z μ x (Y a b f t) := by
    filter_upwards [lt_mem_nhds hL] with b hb
    exact lap_joint S hd ⟨H.ha,hb.le,H.hf⟩ hc
  have hq := (h.congr_of_eventuallyEq he.symm).unique hr
  simp only [Pi.neg_apply,mul_neg] at hq
  exact hq

theorem tilt_by_derivative (S : Solution N μ X w) (hd : DensityPoint P X w t x)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Data f) (hc : Continuous f) (he : 0 < ε) :
    amount P a ε w X t x f =
      Z μ x (Y a (pulse a ε) f t) * pulse a ε * obs μ x (B a (pulse a ε) f t) := by
  have hl := pulse_pos a he
  have hh := differentiate_joint S hd ⟨ha,hl.le,hf⟩ hc hl
  have h₁ : amount P a ε w X t x f =
      -pulse a ε * (∫ ω, lapDerivative X w t x f (pulse a ε) ω ∂P) := by
    rw [amount,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    unfold lapDerivative weightedZ tilt bump
    ring
  rw [h₁,hh]
  ring

end StableHeat.Mix

#print axioms StableHeat.Mix.joint_display
#print axioms StableHeat.Mix.differentiate_joint
#print axioms StableHeat.Mix.tilt_by_derivative

