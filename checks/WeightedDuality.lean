import checks.EnergyEvolution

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
lemma gaussian_cancel (x : ℝ) : weight x * exp (x^2/2) = 1 := by
  rw [weight,← exp_add,← add_div,neg_add_cancel,zero_div,exp_zero]

theorem weighted_pairing (ha : a ∈ Ioo (1:ℝ) 2) (t) (hf : MemLp f 2 m) :
    inner ℝ (entry hf) (state ha t) = Form.Z * ∫ x, f x * deficit a t x := by
  rw [scalar (entry_ae hf) (state_ae ha t),gaussian_integral]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [H,conjugate]
  rw [mul_left_comm,← mul_assoc (weight x),gaussian_cancel,one_mul]

theorem weighted_CS (ha : a ∈ Ioo (1:ℝ) 2) (t) (hf : MemLp f 2 m) :
    Form.Z * (∫ x, f x * deficit a t x) ≤ ‖entry hf‖ * ‖state ha t‖ := by
  rw [← weighted_pairing ha t hf]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

theorem L1_energy (ha : a ∈ Ioo (1:ℝ) 2) (t) :
    Form.Z * (∫ x, |deficit a t x|) ≤ ‖state ha t‖ := by
  have hm : MemLp (fun _ : ℝ => (1:ℝ)) 2 m := memLp_const 1
  have hn : ‖entry hm‖ = 1 := by
    have h : ‖entry hm‖^2 = 1 := by
      rw [norm_ae (entry_ae hm),normSq]
      simp
    nlinarith [norm_nonneg (entry hm)]
  simpa only [one_mul,hn,abs_of_nonneg (deficit_nonneg ha t _)] using weighted_CS ha t hm

end Projection

end Manuscript

#print axioms Manuscript.Projection.gaussian_cancel
#print axioms Manuscript.Projection.weighted_pairing
#print axioms Manuscript.Projection.weighted_CS
#print axioms Manuscript.Projection.L1_energy

