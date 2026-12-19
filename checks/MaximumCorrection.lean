import checks.AbsorptionGenerator

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace LinearEstimate
open StableHeat StableHeat.Heat StableHeat.Form StableHeat.Smoothing
open scoped ContDiff
variable {a b l r s t x y d c h T H L B C D R η ε : ℝ} {f g w φ ψ : ℝ → ℝ} {u v k : SpaceTime}
open StableHeat.Gap (renorm toll)
open StableHeat.Mix (resetTime SpatialDerivative SmoothStart linearSource)

open Details (perturbation errorRate)
def correction (a L l x : ℝ) := perturbation a (L*(exp l)^γ a) x
def maximum (a L l : ℝ) := ⨆ x, |correction a L l x|

lemma Setup.correction_cont (S : Setup a L) (x) :
    Continuous (fun l => correction a L l x) := by
  have h : Continuous (fun l => pointV a L (exp l) (√(exp l)*x)) := by
    rw [← Mix.Y_zero]
    exact continuous_iff_continuousAt.mpr fun l =>
      (S.input.Y_cont (exp_pos l) (√(exp l)*x)).comp_of_eq
        (f := fun r : ℝ => (exp r,√(exp r)*x)) (by fun_prop) rfl
  simp_rw [correction,S.log_shift (exp_pos _),Linear.kill]
  exact continuous_const.sub (continuous_exp.mul (continuous_const.mul
    (h.rpow_const (fun _ => .inr (sub_nonneg.mpr S.ha.1.le)))))

lemma uniform_correction (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c) :
    ∃ B > (0:ℝ), ∀ L ≥ c, ∀ l,
      BddAbove (range fun x => |correction a L l x|) ∧
      maximum a L l ∈ Icc 0 (B * exp (-errorRate a*l)) := by
  obtain ⟨B,hB,h⟩ := log_error ha hc
  refine ⟨B,hB,fun L hL l => ?_⟩
  have he (x) : |correction a L l x| ≤ B * exp (-errorRate a*l) := by
    have hh := h L hL l x
    rw [correction,← exp_mul,abs_of_nonneg hh.1]
    exact hh.2
  have hb : BddAbove (range fun x => |correction a L l x|) :=
    ⟨_,by rintro _ ⟨x,rfl⟩;exact he x⟩
  exact ⟨hb,(abs_nonneg _).trans (le_ciSup hb 0),ciSup_le he⟩

theorem Setup.integrable (S : Setup a L) : IntegrableOn (maximum a L) (Ioi 0) := by
  obtain ⟨B,hB,h⟩ := uniform_correction S.ha S.hL
  have he := h L le_rfl
  have hm : Measurable (maximum a L) :=
    (lowerSemicontinuous_ciSup (f := fun x l => |correction a L l x|)
      (fun l => (he l).1) (fun x => (S.correction_cont x).abs.lowerSemicontinuous)).measurable
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos (Details.error_pos S.ha)) 0).const_mul B).mono'
    hm.aestronglyMeasurable
  filter_upwards with l
  rw [Real.norm_eq_abs,abs_of_nonneg (he l).2.1]
  exact (he l).2.2

end LinearEstimate

end Manuscript

#print axioms Manuscript.LinearEstimate.correction
#print axioms Manuscript.LinearEstimate.maximum
#print axioms Manuscript.LinearEstimate.Setup.correction_cont
#print axioms Manuscript.LinearEstimate.uniform_correction
#print axioms Manuscript.LinearEstimate.Setup.integrable

