import checks.OrderedScales

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)
open Bands Jump.Tune

theorem terminal_short (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (ht : τ ≤ T) (hl : 1 ≤ Lambda a)
    (hb : b ∈ Ioc (0:ℝ) 1) :
    distance T P X Y T b ≤ shortConstant a T * mass μ ^ (1/a) * τ ^ ((3-a)/(2*a)) := by
  obtain ⟨C,_,hc⟩ := finite_scale_estimate hx hy hinc ha hτ ht hl hb
  exact ordered_scales ha hb.1 hl (C := C) (D := distance T P X Y T b)
    (G := shortTime a T μ τ) hc

lemma short_time_zero (ha : a ∈ Ioo (1:ℝ) 2) (T μ) :
    Tendsto (shortTime a T μ) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun τ : ℝ => τ^earlyExponent a) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero (earlyExponent_pos ha)
  have ht := he.const_mul (shortConstant a T * mass μ ^ (1/a))
  rw [mul_zero] at ht
  exact ht

theorem terminal_zero (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hinc : HasIncrements P a X Y u v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hl : 1 ≤ Lambda a) (ht : 0 < T)
    (hh : h ∈ Ioc (0:ℝ) 1) : distance T P X Y T h = 0 :=
  le_antisymm (ge_of_tendsto (short_time_zero ha T μ)
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT ht)).mono fun _ hτ =>
      terminal_short hx hy hinc ha hτ.1 hτ.2 hl hh)) (distance_nn _ _ _ _ _ _)

end Details

end Manuscript

#print axioms Manuscript.Details.terminal_short
#print axioms Manuscript.Details.short_time_zero
#print axioms Manuscript.Details.terminal_zero

