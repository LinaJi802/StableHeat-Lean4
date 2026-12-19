import checks.LogWindow

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
open Shooting
variable {j k : ℝ → ℝ} {m : ℝ} {U V : SpaceTime}
variable (I : Window h l)

namespace Window

lemma third_nn : 0 ≤ I.third := by
  rw [I.log_ratio]
  exact neg_nonneg.mpr (log_nonpos I.pos.1.le I.pos.2)

lemma room (hr : 1 ≤ I.third) (hl : l ≤ T) : I.t ≤ T/exp 1 := by
  rw [I.coordinates.2.1,exp_neg,← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left I.hl.le (exp_pos _) (exp_le_exp.mpr hr)).trans
    (div_le_div_of_nonneg_right hl (exp_pos _).le)

lemma error_range (ha : a ∈ Ioo (1:ℝ) 2) : I.scaleError a ∈ Ioc (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos I.pos.1 _,rpow_le_one I.pos.1.le I.pos.2 (six_omega ha).1.le⟩

lemma error_decays (ha : a ∈ Ioo (1:ℝ) 2) :
    I.z ≤ I.scaleError a ∧ I.z^θ a ≤ I.scaleError a ∧
    exp (-Gap.delta a * log (I.t/I.s)) ≤ I.scaleError a := by
  obtain ⟨_,hb,hc,hd⟩ := six_omega ha
  refine ⟨?_,rpow_le_rpow_of_exponent_ge I.pos.1 I.pos.2 hc,?_⟩
  · simpa only [rpow_one,scaleError] using rpow_le_rpow_of_exponent_ge I.pos.1 I.pos.2 hb
  · rw [I.coordinates.2.2,(I.error_forms a).1]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) I.third_nn)

lemma price_bounds (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < ε) (hh : ε ≤ h) :
    (ε/I.s)^θ a ≤ I.scaleError a ∧ (h/I.s)^θ a ≤ I.scaleError a ∧
    (h/I.t)^θ a ≤ I.scaleError a ∧ I.s/l ≤ I.scaleError a ∧ I.t/l ≤ I.scaleError a := by
  have hb := (I.error_decays ha).1
  have hc := (I.error_decays ha).2.1
  rw [← I.left] at hc
  rw [← I.right] at hb
  refine ⟨?_,hc,?_,(div_le_div_of_nonneg_right I.st I.hl.le).trans hb,hb⟩
  · exact (rpow_le_rpow (div_pos he I.spos).le
      (div_le_div_of_nonneg_right hh I.spos.le) (theta_range ha).1.le).trans hc
  · exact (rpow_le_rpow (div_pos I.hh I.tpos).le
      (div_le_div_of_nonneg_left I.hh.le I.spos I.st) (theta_range ha).1.le).trans hc

end Window

end StableHeat.Mix

#print axioms StableHeat.Mix.Window.room
#print axioms StableHeat.Mix.Window.error_range
#print axioms StableHeat.Mix.Window.error_decays
#print axioms StableHeat.Mix.Window.price_bounds

