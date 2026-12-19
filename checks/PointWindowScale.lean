import checks.WindowScaleLimit
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma half_error : errorConstant (3/2) = 2 / √π := by
  rw [errorConstant,cAlpha,show (2:ℝ)-3/2 = 1/2 by norm_num,Real.Gamma_one_half_eq]
  ring

lemma half_error_one : 1 < errorConstant (3/2) := by
  rw [half_error,one_lt_div (Real.sqrt_pos.mpr Real.pi_pos)]
  exact (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)).mpr (by linarith [Real.pi_lt_four])

lemma half_power (hd : d ∈ Ioc (0:ℝ) (1/100000000)) :
    57600 * d^((3:ℝ)/2) ≤ errorConstant (3/2) * (1/1000000) := by
  have hs : √d ≤ 1/10000 := (Real.sqrt_le_iff.mpr
    ⟨by norm_num,hd.2.trans_eq (by norm_num)⟩)
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add hd.1,Real.rpow_one,← Real.sqrt_eq_rpow,
    show (1:ℝ) + 1/2 = 3/2 by norm_num]
  linarith only [mul_le_mul hd.2 hs (Real.sqrt_nonneg d) (by norm_num),half_error_one]

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.half_error
#print axioms Manuscript.Mesh.half_error_one
#print axioms Manuscript.Mesh.half_power

