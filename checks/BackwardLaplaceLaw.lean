import checks.ExponentialBackward

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

/-- Lines 477–485 on a single stochastic basis. Both the signed noise
and the exponential martingale are evaluated using the same solution. -/
theorem backward_laplace_law (hx : SPDE.Solution N₀ μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hT : 0 ≤ T) (hφ : Heat.Data φ) (hc : Continuous φ) :
    let v := SPDE.reverse T (Heat.functionV a φ)
    (∃ I, IntegralOn N₀ (signedField a u v) T I) ∧
    (∀ I, IntegralOn N₀ (signedField a u v) T I →
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) T,
        SPDE.eval (X t w) (v t) = SPDE.eval μ (v 0) +
          (∫ r in Ioc 0 t, SPDE.eval (X r w) (fun y => v r y ^ a)) + I t w) ∧
    Martingale (fun i : Icc (0:ℝ) T => exponentialTest X v i.val)
      (Growth.Horizon.during ℱ T) P ∧
    ∀ t ∈ Icc (0:ℝ) T, ∀ w, exponentialTest X v t w ∈ Ioc (0:ℝ) 1 := by
  have hv := field_function hφ ha hc
  have hf := (duhamel_function hφ ha).to_backward hv (zero_lt_one.trans ha.1).le
    (fun r => (hφ.sol ha r).nn) T
  obtain ⟨A,_,hb⟩ := (hv.turn T).bound
  have hj : Continuous (uncurry (SPDE.reverse T (Heat.functionV a φ))) :=
    (Cut.Laplace.joint ha hφ hc).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  exact ⟨⟨_,backward_process hx ha hf hT hj hb⟩,fun _ hi =>
    backward_equation hx ha hf hT hj hb hi,exponential_martingale hx ha hf⟩

end Details

end Manuscript

#print axioms Manuscript.Details.backward_laplace_law

