import checks.ContinuousErrorNorm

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
lemma forcing_form (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    inner ℝ (forcing ha t) (state ha t) ≤ maximumError a t * ‖state ha t‖^2 := by
  have hi : Integrable (fun x => perturbation a t x * H a t x) m :=
    (pert_mem ha t).integrable_mul (H_mem ha t)
  have hj := (memLp_two_iff_integrable_sq (H_mem ha t).aestronglyMeasurable).mp (H_mem ha t)
  rw [scalar (forcing_ae ha t) (state_ae ha t),norm_ae (state_ae ha t),normSq,
    ← integral_const_mul]
  refine integral_mono hi (hj.const_mul _) (fun x => ?_)
  rw [perturbation,mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_ciSup (error_bounded ha t) x)) (sq_nonneg _)

theorem spectral_dissipation (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    inner ℝ (state ha t) (tangent ha t) ≤
      (maximumError a t - decayRate a) * ‖state ha t‖^2 := by
  rw [real_inner_comm,operator_equation,inner_add_left,inner_sub_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  have h := Sobolev.K_positive ha (state_in_domain ha t)
  unfold decayRate ρ γ
  linarith only [h,forcing_form ha t]

theorem weighted_norm_antitone (ha : a ∈ Ioo (1:ℝ) 2) :
    Antitone (fun t => ‖state ha t‖^2 * exp (2 * (decayRate a*t - accumulated a t))) := by
  have h (t : ℝ) := (strong_evolution ha t).norm_sq.mul
    (((((hasDerivAt_id' t).const_mul (decayRate a)).sub
      (accumulated_deriv ha t)).const_mul 2).exp)
  apply antitone_of_deriv_nonpos (fun t => (h t).differentiableAt)
  intro t
  rw [(h t).deriv]
  simp only [Pi.sub_apply,mul_one]
  have hi := mul_le_mul_of_nonneg_right (spectral_dissipation ha t)
    (exp_pos (2 * (decayRate a*t - accumulated a t))).le
  linarith only [hi]

end Projection

end Manuscript

#print axioms Manuscript.Projection.forcing_form
#print axioms Manuscript.Projection.spectral_dissipation
#print axioms Manuscript.Projection.weighted_norm_antitone

