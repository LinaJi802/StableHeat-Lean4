import checks.ContinuousEnd

noncomputable section
namespace StableHeat.Gap
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Form Shooting Mix
variable {a l b c d s t T r ε k D C R I : ℝ} {f g : ℝ → ℝ}
  {Q : Frame a} {u v V : SpaceTime} {U : GaussianSpace}
open scoped BoundedContinuousFunction
variable {F G : ℝ →ᵇ ℝ}

namespace FinalFlow
variable (H : FinalFlow Q s T V D)
include H

lemma end_unique (h : Killed s T V u) (he : u s = incoming a s F) (z) :
    H.endTest F z = weight z * gauged a u T z := by
  have e := H.unique (H.solution F) h ((H.start F).trans he.symm)
  rw [H.endTest_eq,gauged,state,e]
  rfl

def endLinear : (ℝ →ᵇ ℝ) →ₗ[ℝ] (ℝ →ᵇ ℝ) where
  toFun := H.endTest
  map_add' F G := by
    ext z
    rw [H.end_unique ((H.solution F).add (H.solution G) H.hs)
      (F := F+G) (by rw [H.start,H.start]; ext; simp [incoming,mul_add])]
    simp only [add_apply,H.endTest_eq,gauged,state,renorm,add_div,mul_add]
  map_smul' c F := by
    ext z
    rw [H.end_unique ((H.solution F).scale H.hs c)
      (F := c • F) (by rw [H.start]; ext; simp [incoming]; ring)]
    simp only [RingHom.id_apply,smul_apply,smul_eq_mul,
      H.endTest_eq,gauged,state,renorm]
    ring

def smoothed : GaussianSpace →L[ℝ] (ℝ →ᵇ ℝ) := H.endLinear.extendOfNorm inclusion

theorem uniform_bound : ‖H.smoothed‖ ≤ smoothingC a D :=
  LinearMap.opNorm_extendOfNorm_le dense_inclusion (smoothingC_nn _ _) H.endTest_le

theorem smoothed_tests (F : ℝ →ᵇ ℝ) : H.smoothed (inclusion F) = H.endTest F :=
  LinearMap.extendOfNorm_eq (f := H.endLinear) dense_inclusion ⟨_,H.endTest_le⟩ F

end FinalFlow

end StableHeat.Gap

#print axioms StableHeat.Gap.FinalFlow.uniform_bound
#print axioms StableHeat.Gap.FinalFlow.smoothed_tests

