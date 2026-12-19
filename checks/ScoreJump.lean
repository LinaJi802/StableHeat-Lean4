import checks.BeforeMark

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper
variable {ξ : Mark} {H : Twin N μ η X Y u u'}

namespace Paired
variable (U : Paired a X Y u u' w₀ ξ)
include U
omit m [IsProbabilityMeasure P]

lemma relative (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : ξ.1 ≤ t)
    (hd : 0 < beforeGap X Y a h t x ξ.1 w₀) :
    beforeB X Y u u' a h t x w₀ ξ ∈ Icc 0
      (dx a (cone a (t+h) x ξ.1) (u ξ.1 w₀) (u' ξ.1 w₀) ξ.2.1 /
        beforeGap X Y a h t x ξ.1 w₀ * ξ.2.2) :=
  boost_bound hd (U.offset_nn (zero_lt_one.trans ha.1)
    (infinite_data ha (show 0 < t+h-ξ.1 by linarith) x)) U.mark.le

theorem multiplier_at (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : ξ.1 ≤ t)
    (hd : 0 < beforeGap X Y a h t x ξ.1 w₀) (z : ℝ) :
    Laplace.G X Y a z h t x ξ.1 w₀ =
      beforeG X Y a z h t x ξ.1 w₀ * changeAt X Y u u' a 1 h t x w₀ ξ := by
  have hv : BB (cone a (t+h) x ξ.1) :=
    (infinite_data ha (show 0 < t+h-ξ.1 by linarith) x).toBB
  rw [Laplace.G,beforeG,Laplace.score_eq,Laplace.score_eq,U.old hv,U.gap hv,
    changeAt,beforeB,one_mul]
  unfold beforeGap at *
  rw [multiplier hd]
  ring

end Paired

omit m [IsProbabilityMeasure P] in
lemma left_floor (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hs : s ∈ Ioc 0 t)
    (hx : IsCadlag (fun r => X (max r 0) w₀)) (hy : IsCadlag (fun r => Y (max r 0) w₀))
    (hg : ∀ r ∈ Icc 0 t, δ ≤ Laplace.G X Y a z h t x r w₀) :
    δ ≤ beforeG X Y a z h t x s w₀ := by
  refine ge_of_tendsto (before_limit ha hh hs hx hy z x) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds hs.1)] with r hr he
  exact hg _ ⟨he,(show r < s from hr).le.trans hs.2⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Paired.relative
#print axioms StableHeat.Growth.Sampling.Paired.multiplier_at
#print axioms StableHeat.Growth.Sampling.left_floor

