import checks.RegularizationRate
import StableHeat.Absorb.Scale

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
open Jump.Tune

theorem exact_k (ha : a ∈ Ioo (1:ℝ) 2) (hH : 0 < H) (hL : 1 ≤ L) :
    let δ := (atH a hL H).δ
    let c := price a
    (∫ h in Ioc 0 H, (atH a hL H).k a h) =
      2*c/(3-a)*δ^(1-a)*H^((3-a)/2) ∧
      2*c/(3-a)*δ^(1-a)*H^((3-a)/2) = 2*c/(3-a) := by
  have he : drain a = (3-a)/2 := by unfold drain; ring
  have hl : 0 < 3-a := by linarith [ha.2]
  have hi : (∫ h in Ioc 0 H, (atH a hL H).k a h) =
      2*price a/(3-a)*(atH a hL H).δ^(1-a)*H^((3-a)/2) := by
    unfold Tune.k
    rw [integral_const_mul,heatPow_total ha hH.le,he]
    field_simp
  refine ⟨hi,hi.symm.trans ?_⟩
  have hu := k_mass ha hH (show (0:ℝ) < 1 by norm_num) hL
  rw [one_mul,one_rpow,mul_one,he] at hu
  rw [hu]
  field_simp

end Details

end Manuscript

#print axioms Manuscript.Details.exact_k

