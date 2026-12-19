import checks.StrongLogEvolution

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
lemma H_diff (ha : a ∈ Ioo (1:ℝ) 2) (t) : Differentiable ℝ (H a t) :=
  fun x => (conjugate_first (f := deficit a t)
    (fun y => (deficit_x ha t y).differentiableAt) x).differentiableAt

lemma H_diff_two (ha : a ∈ Ioo (1:ℝ) 2) (t) : Differentiable ℝ (deriv (H a t)) :=
  fun x => (conjugate_second (f := deficit a t)
    (fun y => (deficit_x ha t y).differentiableAt)
    (fun y => (deficit_xx ha t y).differentiableAt) x).differentiableAt

lemma slope_continuous (ha : a ∈ Ioo (1:ℝ) 2) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Mix.slope a (f x) (g x)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_const.mul (((hf.comp continuous_fst).add
    (continuous_snd.mul ((hg.comp continuous_fst).sub (hf.comp continuous_fst)))).rpow_const
      (fun _ => .inr (sub_nonneg.mpr ha.1.le)))

lemma error_space (ha : a ∈ Ioo (1:ℝ) 2) (t) : Continuous (remainder a t) := by
  have hp : Continuous (stepU a t) :=
    continuous_iff_continuousAt.mpr fun x => (step_dx ha t x).continuousAt
  have hf : Continuous (StableHeat.F a) := by
    rw [F_eq ha]
    exact continuous_iff_continuousAt.mpr fun x => (((Shooting.canonical a ha).dF x)).continuousAt
  exact (Sobolev.potential_bound ha).continuous.sub (slope_continuous ha hp hf)

lemma error_cap (ha : a ∈ Ioo (1:ℝ) 2) (t x) : |remainder a t x| ≤ StableHeat.W a 0 := by
  have h := (Mix.slope_bounds ha (step_range ha t x).1 (step_range ha t x).2).1
  have hp := mul_nonneg (zero_le_one.trans ha.1.le) (rpow_nonneg (step_range ha t x).1 (a-1))
  rw [abs_of_nonneg (remainder_estimate ha t x).1,remainder]
  exact (sub_le_self _ (hp.trans h)).trans
    ((le_abs_self _).trans ((Sobolev.potential_bound ha).bound x))

def perturbation (a t x : ℝ) := remainder a t x * H a t x

lemma pert_continuous (ha : a ∈ Ioo (1:ℝ) 2) (t) : Continuous (perturbation a t) :=
  (error_space ha t).mul (H_diff ha t).continuous

end Projection

end Manuscript

#print axioms Manuscript.Projection.H_diff
#print axioms Manuscript.Projection.H_diff_two
#print axioms Manuscript.Projection.slope_continuous
#print axioms Manuscript.Projection.error_space
#print axioms Manuscript.Projection.error_cap
#print axioms Manuscript.Projection.perturbation
#print axioms Manuscript.Projection.pert_continuous

