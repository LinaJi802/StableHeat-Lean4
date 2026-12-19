import checks.AveragedFormula
import StableHeat.Cut.Error

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable {δ : ℝ} {F : Ω → Lone T}
open SPDE.Dynkin Levy
variable {φ : ℝ → ℝ} {w : ℝ}

def errorConstant (a : ℝ) := cAlpha a * ((2-a)⁻¹ + a⁻¹)

lemma exact_error_constant (a d : ℝ) :
    Cut.err a d = errorConstant a * d^(2-a) := by
  rw [Cut.err,errorConstant,one_div,one_div]
  ring

theorem exact_noise_error (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hw : 0 ≤ w) :
    (∫ z, |z * w^(1/a) - Cut.J a d w z|^2 ∂nu a) =
        w * (∫ r, min r d ^ 2 ∂nu a) ∧
    w * (∫ r, min r d ^ 2 ∂nu a) = errorConstant a * w * d^(2-a) := by
  have hm : Measurable (fun z => (root a w*z - Cut.J a d w z)^2) := by
    unfold Cut.J
    fun_prop
  have he := Cut.square_error ha hd hw
  simp_rw [sq_abs,mul_comm _ (w^(1/a))]
  rw [Cut.quadratic ha hd]
  constructor
  · change (∫ z, (root a w*z - Cut.J a d w z)^2 ∂nu a) = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hm.aestronglyMeasurable,he,ENNReal.toReal_ofReal (mul_nonneg hw (Cut.err_pos ha hd).le)]
  · rw [exact_error_constant]
    ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.exact_error_constant
#print axioms Manuscript.Mesh.exact_noise_error

