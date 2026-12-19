import checks.EvolvedMeasure

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

def regularize (φ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  cutoff ((n:ℝ)+1) * mollify (eta n) φ

theorem regularize_test (hφ : BB φ) (n : ℕ) : Test (regularize φ n) := by
  have h := cutoff_test (show (0:ℝ) < n + 1 by positivity)
  exact ⟨h.1.mul ((eta_test n).mollify_smooth hφ).smooth,h.2.mul_right⟩

theorem regularize_nn (hp : ∀ x, 0 ≤ φ x) (n : ℕ) (x) : 0 ≤ regularize φ n x :=
  mul_nonneg (cutoff_nn _ _) (integral_nonneg fun _ => mul_nonneg (eta_nn _ _) (hp _))

theorem regularize_bound (hb : ∀ x, |φ x| ≤ B) (n : ℕ) (x) : |regularize φ n x| ≤ B := by
  have hv := (eta_test n).bound_mollify hb x
  rw [eta_one,one_mul] at hv
  rw [regularize,Pi.mul_apply,abs_mul,abs_of_nonneg (cutoff_nn _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le _ _)).trans hv

theorem regularize_limit (hc : Continuous φ) (x) :
    Tendsto (fun n => regularize φ n x) atTop (𝓝 (φ x)) := by
  apply (eta_limit hc x).congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop |x|)]
    with n hn
  rw [regularize,Pi.mul_apply,cutoff_one (by positivity) (by linarith),one_mul]

end Details

end Manuscript

#print axioms Manuscript.Details.regularize_test
#print axioms Manuscript.Details.regularize_nn
#print axioms Manuscript.Details.regularize_bound
#print axioms Manuscript.Details.regularize_limit

