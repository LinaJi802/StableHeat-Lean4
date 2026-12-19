import checks.LateObservation
import StableHeat.Gap.Upper

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}
variable (I : Window h l)

lemma six_omega (ha : a ∈ Ioo (1:ℝ) 2) :
    0 < 6*omega a ∧ 6*omega a ≤ 1 ∧ 6*omega a ≤ θ a ∧ 6*omega a ≤ Gap.delta a := by
  refine ⟨mul_pos (by norm_num) (omega_bounds ha).1,?_⟩
  rw [omega,mul_div_cancel₀ _ (by norm_num : (6:ℝ) ≠ 0)]
  have hh := min_le_left (min (1:ℝ) (θ a)) (gap a)
  exact ⟨hh.trans (min_le_left _ _),hh.trans (min_le_right _ _),
    (min_le_right _ _).trans (Gap.gap_upper ha)⟩

namespace Window

def third (_I : Window h l) := log (l/h)/3

def scaleError (I : Window h l) (a : ℝ) := I.z^(6*omega a)

lemma log_ratio : I.third = -log I.z := by
  have hh := I.hh
  have hl := I.hl
  have h : l/h = (h/l)⁻¹ := by rw [inv_div]
  rw [third,h,I.eqn,log_inv,log_rpow I.pos.1]
  ring

lemma coordinates :
    I.s = h * exp I.third ∧ I.t = l * exp (-I.third) ∧ log (I.t/I.s) = I.third := by
  have hp := I.pos.1
  rw [I.log_ratio,neg_neg,exp_neg,exp_log hp]
  refine ⟨?_,?_,?_⟩
  · rw [← I.left,inv_div,mul_div_cancel₀ _ I.hh.ne']
  · rw [← I.right,mul_div_cancel₀ _ I.hl.ne']
  · rw [← I.mid,← log_inv,inv_div]

lemma error_forms (a) :
    I.scaleError a = exp (-(6*omega a)*I.third) ∧
    I.scaleError a = (h/l)^(2*omega a) := by
  rw [scaleError,I.log_ratio,I.eqn,← rpow_mul I.pos.1.le,rpow_def_of_pos I.pos.1,
    rpow_def_of_pos I.pos.1]
  constructor <;> congr 1 <;> ring

end Window

end StableHeat.Mix

#print axioms StableHeat.Mix.six_omega
#print axioms StableHeat.Mix.Window.log_ratio
#print axioms StableHeat.Mix.Window.coordinates
#print axioms StableHeat.Mix.Window.error_forms

