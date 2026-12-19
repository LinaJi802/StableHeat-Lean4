import checks.InitialScoreBound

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
open Physical
variable (q : Jump.Tune)
variable {b H L : ℝ}

def earlyExponent (a : ℝ) := (3-a)/(2*a)
def shortConstant (a T : ℝ) := holderConstant a T / drain a ^ (1/a)
def shortTime (a T : ℝ) (μ : State) (τ : ℝ) :=
  shortConstant a T * mass μ ^ (1/a) * τ ^ earlyExponent a

lemma earlyExponent_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < earlyExponent a :=
  div_pos (by linarith [ha.2]) (by linarith [ha.1])

lemma earlyExponent_eq (ha : 1 < a) : drain a * (1/a) = earlyExponent a := by
  have := zero_lt_one.trans ha
  unfold drain earlyExponent
  field_simp
  ring

lemma reflectedArea_nn (hh : 0 < h) (a τ : ℝ) : 0 ≤ reflectedArea a τ h :=
  integral_nonneg fun r => (reflected_pos hh a τ r).le

lemma reflected_short (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (T μ) :
    holderConstant a T * (mass μ * reflectedArea a τ h) ^ (1/a) ≤ shortTime a T μ τ := by
  have hp := zero_lt_one.trans ha.1
  have hd := drain_pos ha
  have hm := mass_nn μ
  have hr := reflectedArea_nn hh a τ
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (mul_nonneg hm hr)
    (mul_le_mul_of_nonneg_left (reflected_budget ha hτ hh).le hm)
    (by positivity : 0 ≤ 1/a)) (holderConstant_nn ha.1 T)).trans_eq ?_
  rw [mul_rpow hm (by positivity),div_rpow (by positivity) hd.le,← rpow_mul hτ,
    earlyExponent_eq ha.1,shortTime,shortConstant]
  ring

theorem uniform_short_time (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (ht : τ+h ≤ T+1) :
    score q T P X Y τ h ≤ unitCap T * psiCost P X Y τ h ∧
    unitCap T * psiCost P X Y τ h ≤
      holderConstant a T * (mass μ * ∫ r in Ioc (0:ℝ) τ, (τ+h-r)^((1-a)/2)) ^ (1/a) ∧
    holderConstant a T * (mass μ * ∫ r in Ioc (0:ℝ) τ, (τ+h-r)^((1-a)/2)) ^ (1/a) ≤
      shortTime a T μ τ := by
  rw [← reflectedArea_eq]
  refine ⟨score_first_moment q hx hy ha hτ hh ht,?_,reflected_short ha hτ hh T μ⟩
  rw [← firstMomentCap_scale ha.1 (mul_nonneg (mass_nn μ) (reflectedArea_nn hh a τ))]
  exact mul_le_mul_of_nonneg_left (first_moment hx hy ha hτ hh).le (unitCap_pos T).le

theorem uniform_score (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (ht : τ+h ≤ T+1) :
    score q T P X Y τ h ≤ shortTime a T μ τ := by
  obtain ⟨hu,hv,hw⟩ := uniform_short_time q hx hy ha hτ hh ht
  exact hu.trans (hv.trans hw)

end Details

end Manuscript

#print axioms Manuscript.Details.earlyExponent_pos
#print axioms Manuscript.Details.earlyExponent_eq
#print axioms Manuscript.Details.reflectedArea_nn
#print axioms Manuscript.Details.reflected_short
#print axioms Manuscript.Details.uniform_short_time
#print axioms Manuscript.Details.uniform_score

