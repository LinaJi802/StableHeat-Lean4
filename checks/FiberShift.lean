import checks.RealMultiplier

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {A : Set Ω}
  {X Y : Path Ω} {ξ ξ' : Density Ω} {μ η : State}
  {f d g e : Surface} {z h x : ℝ}

variable {H : Twin N μ η X Y ξ ξ'} [IsProbabilityMeasure P]
open Laplace

variable (q : Share H z) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h)
  (he : 0 < Laplace.start μ η a z h t x)
include q ht hh he

theorem fiber_shift :
    Shift P (fiber P X Y μ η a z h t x) N t 1 (earlyChange X Y ξ ξ' a 1 h t x)
      (G X Y a (z*Laplace.start μ η a z h t x) h t x)
      (priorG X Y a (z*Laplace.start μ η a z h t x) h t x)
      (gapJump a X Y ξ ξ' (z*Laplace.start μ η a z h t x) h t x) := by
  refine base_shift N ?_ (gap_process H ht hh _ _) (earlyChange_mark H 1 h t x)
    (fun _ => ENNReal.ofReal_ne_top) ?_ (G_intensity H ht.2 _ _ _) (G_multiply q ht.2 hh he)
  · have hl : high (G X Y a (z*Laplace.start μ η a z h t x) h t x) = ratioG X Y μ η a z h t x := by
      funext s w
      rw [high,ratioG,G_div]
    rw [hl]
    exact fiber_history q ht hh he
  filter_upwards [bounds q ht.2 hh x] with w hw s hs
  rw [G_div]
  exact div_nonneg (hw s hs).1 he.le

theorem fiber_process {L L₀ : Track Ω} {D J : Fee Ω}
    (hl : Process P N t 1 L L₀ D J) (hd : MarkReal ℱ D) :
    Process (fiber P X Y μ η a z h t x) N t (earlyChange X Y ξ ξ' a 1 h t x)
      L L₀ (revised 1 (earlyChange X Y ξ ξ' a 1 h t x) D J) J := by
  have := fiber_prob q ht hh he
  exact (fiber_shift q ht hh he).process hl hd

theorem fiber_gap :
    Process (fiber P X Y μ η a z h t x) N t (earlyChange X Y ξ ξ' a 1 h t x)
      (G X Y a z h t x) (priorG X Y a z h t x)
      (revised 1 (earlyChange X Y ξ ξ' a 1 h t x) 0 (gapJump a X Y ξ ξ' z h t x))
      (gapJump a X Y ξ ξ' z h t x) :=
  fiber_process q ht hh he (gap_process H ht hh z x) (MarkReal.const ℱ 0)

theorem fiber_low :
    Process (fiber P X Y μ η a z h t x) N t (earlyChange X Y ξ ξ' a 1 h t x)
      (currentExp Y (cone a (t+h) x)) (previousExp Y (cone a (t+h) x))
      (revised 1 (earlyChange X Y ξ ξ' a 1 h t x) 0 (expJump a Y (cone a (t+h) x) ξ'))
      (expJump a Y (cone a (t+h) x) ξ') :=
  fiber_process q ht hh he (cone_process H.ha hh (H.low.shrink ht.2) ht.1 x)
    (MarkReal.const ℱ 0)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_shift
#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_process
#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_gap
#print axioms StableHeat.Growth.Sampling.Quadratic.fiber_low

