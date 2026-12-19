import checks.ModalVariation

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
lemma mass_strict (ha : a ∈ Ioo (1:ℝ) 2) : StrictMono (massAt a) :=
  fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (gamma_pos ha))

lemma step_incr (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) (x) :
    stepU a s x ≤ stepU a t x ∧
    stepU a t x - stepU a s x ≤ (massAt a t - massAt a s) * Form.Z := by
  have h := (mass_strict ha).monotone hst
  refine ⟨point_mono ha (exp_pos _).le h zero_lt_one x,?_⟩
  rcases hst.eq_or_lt with h|h
  · simp [h]
  have hi := (input ha s).increment_bound (sub_pos.mpr (mass_strict ha h)) zero_lt_one x
  rw [add_sub_cancel,Mix.Y_zero,Mix.Y_zero,sqrt_one,div_one] at hi
  exact hi

def modulus (a t s : ℝ) := a * (|massAt a t - massAt a s| * Form.Z)^(a-1)

lemma modulus_symmetric (a s t : ℝ) : modulus a s t = modulus a t s := by
  rw [modulus,abs_sub_comm]
  rfl

lemma error_change (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) (x) :
    remainder a t x ≤ remainder a s x ∧
    remainder a s x - remainder a t x ≤ modulus a t s := by
  obtain ⟨hs,hu⟩ := step_range ha s x
  have hf := hs.trans hu
  obtain ⟨he,hb⟩ := step_incr ha hst x
  unfold remainder modulus
  rw [abs_of_nonneg (sub_nonneg.mpr ((mass_strict ha).monotone hst))]
  refine ⟨sub_le_sub_left (Mix.slope_mono ha hs hf he le_rfl) _,?_⟩
  rw [sub_sub_sub_cancel_left]
  exact Mix.slope_cost ha hs hf he le_rfl hb (by rw [sub_self]; exact (sub_nonneg.mpr he).trans hb)

theorem max_change (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) :
    maximumError a t ≤ maximumError a s ∧
    maximumError a s ≤ maximumError a t + modulus a t s := by
  constructor
  · apply ciSup_le
    intro x
    refine le_trans ?_ (le_ciSup (error_bounded ha s) x)
    rw [abs_of_nonneg (remainder_estimate ha t x).1,abs_of_nonneg (remainder_estimate ha s x).1]
    exact (error_change ha hst x).1
  apply ciSup_le
  intro x
  have h := le_ciSup (error_bounded ha t) x
  rw [abs_of_nonneg (remainder_estimate ha s x).1]
  exact (sub_le_iff_le_add'.mp (error_change ha hst x).2).trans
    (add_le_add ((le_abs_self _).trans h) le_rfl)

end Projection

end Manuscript

#print axioms Manuscript.Projection.mass_strict
#print axioms Manuscript.Projection.step_incr
#print axioms Manuscript.Projection.modulus
#print axioms Manuscript.Projection.modulus_symmetric
#print axioms Manuscript.Projection.error_change
#print axioms Manuscript.Projection.max_change

