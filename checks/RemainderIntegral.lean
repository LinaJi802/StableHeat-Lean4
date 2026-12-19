import checks.LogGaussian
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

variable {a : ℝ}

def maximumError (a l : ℝ) := ⨆ x, |remainder a l x|

lemma error_continuous (ha : a ∈ Ioo (1:ℝ) 2) (x : ℝ) :
    Continuous (fun l => remainder a l x) := by
  have hu : Continuous (fun l => stepU a l x) :=
    continuous_iff_continuousAt.mpr fun l => (step_evolution ha l x).continuousAt
  apply continuous_const.sub
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact continuous_const.mul (((hu.comp continuous_fst).add
    (continuous_snd.mul (continuous_const.sub (hu.comp continuous_fst)))).rpow_const
      (fun _ => .inr (sub_nonneg.mpr ha.1.le)))

lemma error_bounded (ha : a ∈ Ioo (1:ℝ) 2) (l : ℝ) :
    BddAbove (range fun x => |remainder a l x|) := by
  obtain ⟨C,hC,h⟩ := (Shooting.canonical a ha).above (3/8) (by norm_num) (by norm_num)
  refine ⟨C ^ (a-1),?_⟩
  rintro _ ⟨x,rfl⟩
  dsimp only
  obtain ⟨hr,he⟩ := remainder_estimate ha l x
  rw [abs_of_nonneg hr]
  have hu := step_range ha l x
  apply he.trans
  apply Real.rpow_le_rpow (sub_nonneg.mpr hu.2) _ (sub_nonneg.mpr ha.1.le)
  apply (sub_le_self _ hu.1).trans
  rw [F_eq ha]
  exact (h x).trans (mul_le_of_le_one_right hC.le (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))))

lemma error_measurable (ha : a ∈ Ioo (1:ℝ) 2) : Measurable (maximumError a) :=
  (lowerSemicontinuous_ciSup (f := fun x l => |remainder a l x|)
    (error_bounded ha) (fun x => (error_continuous ha x).abs.lowerSemicontinuous)).measurable

theorem uniform_error (ha : a ∈ Ioo (1:ℝ) 2) :
    (∀ l, 0 ≤ maximumError a l) ∧ ∃ B > 0, ∀ l,
      maximumError a l ≤ B * exp (-errorRate a*l) := by
  obtain ⟨B,hB,h⟩ := step_error_decay ha
  refine ⟨fun l => (abs_nonneg _).trans (le_ciSup (error_bounded ha l) 0),B,hB,?_⟩
  intro l
  apply ciSup_le
  intro x
  rw [abs_of_nonneg (h l x).1]
  exact (h l x).2

theorem error_integrable (ha : a ∈ Ioo (1:ℝ) 2) :
    IntegrableOn (maximumError a) (Ioi 0) := by
  obtain ⟨hn,B,hB,h⟩ := uniform_error ha
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (error_pos ha)) 0).const_mul B).mono'
    (error_measurable ha).aestronglyMeasurable
  filter_upwards with l
  rw [Real.norm_eq_abs,abs_of_nonneg (hn l)]
  exact h l

end Details

end Manuscript

#print axioms Manuscript.Details.error_continuous
#print axioms Manuscript.Details.error_measurable
#print axioms Manuscript.Details.uniform_error
#print axioms Manuscript.Details.error_integrable

