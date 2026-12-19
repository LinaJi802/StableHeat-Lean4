import checks.WindowMean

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
open Poisson
variable {A B H V : SPDE.Density Ω} {G : Ω → Lone T}
  {Y : Ω → ℝ} {N : Noise a P ℱ} {I J : ℝ → Ω → ℝ}
variable {D₁ D₂ D₃ : Poisson.Field Ω} {b L : ℝ}
variable {p : StableHeat.Mark} {K : ℝ → Ω → ℝ}
variable {Z : SPDE.Path Ω}
variable {κ : ℕ → ℕ} {q : ℚ} {ψ : ℝ → ℝ} {g' : ℝ → ℝ}

def beyond (n : ℕ) (x : ℝ) := 1 - window n x

lemma beyond_meas (n) : Measurable (beyond n) := measurable_const.sub (window_test n).meas

lemma tail_power_point (ha : 1 < a) (hv : 0 ≤ v) (n x) :
    |beyond n x * root a v|^a ≤ v * beyond n x := by
  have h₀ := zero_lt_one.trans ha
  have hb : beyond n x ∈ Icc (0:ℝ) 1 := tail_bounds n (0,x)
  rw [abs_of_nonneg (mul_nonneg hb.1 (root_nonneg a hv)),mul_rpow hb.1 (root_nonneg a hv),
    root_pow h₀ hv,mul_comm v]
  rcases hb.1.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow h₀.ne']
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_ge h hb.2 ha.le).trans_eq (rpow_one _)) hv

theorem LimitField.tail_power (hu : LimitField N μ T u) (ha : 1 < a) (n) :
    inputPower P a T (amplitude a (beyond n) u) ≤
      ENNReal.ofReal (1^a * ∫ w, outerMass n T u w ∂P) := by
  refine power_by_budget (amplitude_pred _ (beyond_meas n) hu.pred)
    (by positivity) (hu.outer_budget n) ?_
  filter_upwards [hu.finite] with w hw
  rw [Real.one_rpow,one_mul,outerMass,ofReal_integral_eq_lintegral_ofReal (tail_int hw)
    (ae_of_all _ fun _ => mul_nonneg (hu.nonneg _ _ _) (tail_bounds _ _).1)]
  exact lintegral_mono fun z =>
    ENNReal.ofReal_le_ofReal (tail_power_point ha (hu.nonneg z.1 w z.2) n z.2)

theorem LimitField.tail_peak [IsProbabilityMeasure P] (hu : LimitField N μ T u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hT : 0 ≤ T)
    (hj : IntegralOn N (tested a (fun _ => 1) u) T J)
    (hi : IntegralOn N (tested a (window n) u) T I) :
    Budget P (peak (J-I) T) (weakFactor a * 1 * (∫ w, outerMass n T u w ∂P)^(1/a)) := by
  have hp := amplitude_pred a (beyond_meas n) hu.pred
  have hg : IntegralOn N (tested a (beyond n) u) T (J-I) := by
    refine integral_subtract hj hi fun w p => ?_
    simp only [tested,linearField,amplitude,beyond,weightedRoot,sub_mul]
  exact peak_by_power ha hT hg (linearField_known hp) hp (self_control _ _ _ _)
    zero_le_one (hu.outer_budget n).pos (hu.tail_power ha.1 n)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.tail_power_point
#print axioms Manuscript.Mesh.LimitField.tail_power
#print axioms Manuscript.Mesh.LimitField.tail_peak

