import checks.StrengthEvolution
import checks.BaseModeInDomain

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
lemma unit_weight (x : ℝ) : exp (x^2/2)*Heat.K 1 x = Form.Z := by
  rw [Heat.K,sqrt_one,div_one,mul_one,mul_left_comm,← exp_add,← add_div,
    add_neg_cancel,zero_div,exp_zero,mul_one]

def derivBound (a t : ℝ) := Form.Z * (massAt a t * γ a)

lemma derivBound_mono (ha : a ∈ Ioo (1:ℝ) 2) : Monotone (derivBound a) := by
  intro s t hst
  have h₁ := gamma_pos ha
  have h₂ := Form.Z_pos
  unfold derivBound massAt
  gcongr

theorem Hdot_range (ha : a ∈ Ioo (1:ℝ) 2) (t x : ℝ) :
    Hdot a t x ∈ Icc (-(derivBound a t)) 0 := by
  have h := (input ha t).B_bounds zero_lt_one x
  have hp : 0 ≤ massAt a t * γ a := mul_nonneg (exp_pos _).le (gamma_pos ha).le
  rw [Hdot,mul_neg,← mul_assoc]
  refine ⟨neg_le_neg (mul_le_mul_of_nonneg_right ?_ hp),
    neg_nonpos.mpr (mul_nonneg (mul_nonneg (exp_pos _).le h.1) hp)⟩
  exact (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le).trans_eq (unit_weight x)

lemma Hdot_bound (ha : a ∈ Ioo (1:ℝ) 2) (hst : s ≤ t) (x) :
    ‖Hdot a s x‖ ≤ derivBound a t := by
  rw [Real.norm_eq_abs,abs_of_nonpos (Hdot_range ha s x).2]
  exact (neg_le.mp (Hdot_range ha s x).1).trans (derivBound_mono ha hst)

lemma Hdot_mem (ha : a ∈ Ioo (1:ℝ) 2) (t) : MemLp (Hdot a t) 2 m :=
  MemLp.of_bound (Hdot_continuous ha t).aestronglyMeasurable (derivBound a t)
    (ae_of_all _ (Hdot_bound ha le_rfl))

lemma envelope_mem (ha : a ∈ Ioo (1:ℝ) 2) : MemLp (conjugate (StableHeat.F a)) 2 m := by
  rw [F_eq ha]
  have h := (Sobolev.base_mem (Shooting.canonical a ha) (Shooting.canonical_even ha)).f_mem
  exact h.ae_eq (ae_of_all _ fun t => by
    rw [StableHeat.Profile.conjF,conjugate,show (1:ℝ)/2*t^2 = t^2/2 by ring])

lemma H_bounds (ha : a ∈ Ioo (1:ℝ) 2) (t x) :
    H a t x ∈ Icc (0:ℝ) (conjugate (StableHeat.F a) x) :=
  ⟨mul_nonneg (exp_pos _).le (deficit_nonneg ha t x),
    mul_le_mul_of_nonneg_left (sub_le_self _ (step_range ha t x).1) (exp_pos _).le⟩

theorem H_mem (ha : a ∈ Ioo (1:ℝ) 2) (t) : MemLp (H a t) 2 m := by
  apply (envelope_mem ha).mono' (conjugate_continuous ha t).aestronglyMeasurable
  filter_upwards with x
  change ‖H a t x‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (H_bounds ha t x).1]
  exact (H_bounds ha t x).2

end Projection

end Manuscript

#print axioms Manuscript.Projection.unit_weight
#print axioms Manuscript.Projection.derivBound_mono
#print axioms Manuscript.Projection.Hdot_range
#print axioms Manuscript.Projection.Hdot_bound
#print axioms Manuscript.Projection.Hdot_mem
#print axioms Manuscript.Projection.envelope_mem
#print axioms Manuscript.Projection.H_bounds
#print axioms Manuscript.Projection.H_mem

