import checks.HeatTerminalBound

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
open Bands Jump

def powerConstant (a : ℝ) := Both.cap a/√a
lemma powerConstant_pos (ha : 0 < a) : 0 < powerConstant a :=
  div_pos (Both.cap_pos a) (sqrt_pos.mpr ha)

lemma power_gaussian (ha : 0 < a) (hh : 0 < h) (x : ℝ) :
    Heat.K h x ^ a = powerConstant a * heatPow a h * Heat.K (h/a) x := by
  have hk : (Form.Z/√h)^(a-1) = Both.cap a*heatPow a h := by
    rw [div_rpow Form.Z_pos.le (sqrt_nonneg _),sqrt_eq_rpow,← rpow_mul hh.le,
      Both.cap,heatPow,show (1-a)/2 = -(1/2*(a-1)) by ring,rpow_neg hh.le,div_eq_mul_inv]
  have hp : 0 < Form.Z/√h := div_pos Form.Z_pos (sqrt_pos.mpr hh)
  have he : (Form.Z/√h)^a = powerConstant a * heatPow a h * (Form.Z/√(h/a)) := by
    calc
      _ = (Form.Z/√h)^(a-1) * (Form.Z/√h) := by rw [← rpow_add_one hp.ne',sub_add_cancel]
      _ = _ := by rw [hk,powerConstant,sqrt_div hh.le]; field_simp
  rw [Heat.K,Heat.K,mul_rpow hp.le (exp_pos _).le,← Real.exp_mul,he,mul_assoc]
  rw [show -(x^2)/(2*h)*a = -(x^2)/(2*(h/a)) by field_simp]

theorem heat_power_mass (ha : 0 < a) (hh : 0 < h) (y : ℝ) :
    Integrable (fun x => heatTest h x y ^ a) ∧
    (∫ x, heatTest h x y ^ a) = powerConstant a * heatPow a h := by
  have he x : heatTest h x y ^ a = powerConstant a * heatPow a h * Heat.K (h/a) (x-y) := by
    rw [heatTest,← neg_sub x y,Heat.K_even h,power_gaussian ha hh]
  simp_rw [he]
  rw [integral_const_mul,Heat.K_mass (div_pos hh ha),mul_one]
  exact ⟨(Heat.K_integrable (div_pos hh ha) _).const_mul _,rfl⟩

end Details

end Manuscript

#print axioms Manuscript.Details.powerConstant_pos
#print axioms Manuscript.Details.power_gaussian
#print axioms Manuscript.Details.heat_power_mass

