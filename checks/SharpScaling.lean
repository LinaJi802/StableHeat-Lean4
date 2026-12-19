import checks.ComparableScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C H L b k ε : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
open Geometric Jump.Tune
variable {d : ℝ → ℝ}

theorem sharp_scale (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h)
    (hi : Integrable (q.Rₛ a h u v) (zone θ P τ T)) (hk : q.B ≤ k*h^γ a) :
    ENNReal.ofReal (q.meanR θ T P τ a h u v) ≤
      ENNReal.ofReal (h^(Lambda a-1)) * (ENNReal.ofReal ((2*q.L)^(a-1)) *
        (ENNReal.ofReal (h^(-Rr a)) * ∫⁻ w, ENNReal.ofReal (Both.restricted a k h u v w)
          ∂zone θ P τ T)) := by
  have hl := q.L_pos
  have hn : 0 ≤ᵐ[zone θ P τ T] q.Rₛ a h u v := by
    filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hf hg
    exact q.R_nn _ hh hf.slice hg.slice _
  rw [meanR,ofReal_integral_eq_lintegral_ofReal hi hn,← mul_assoc,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hf hg
  rw [← ENNReal.ofReal_mul (by positivity),mul_comm (h^(Lambda a-1)),mul_assoc _ (h^(Lambda a-1)),
    ← rpow_add hh,← sub_eq_add_neg]
  exact ENNReal.ofReal_le_ofReal (q.R_sharp ha hh hf.slice hg.slice w.1 hk)

end Details

end Manuscript

#print axioms Manuscript.Details.sharp_scale

