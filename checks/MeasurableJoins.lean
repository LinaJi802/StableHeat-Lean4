import checks.TrialExtension

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

lemma meas_cut (hi : ContinuousOn f (Icc 0 p.b)) (ho : Continuous u) :
    Measurable fun x => if |x| ≤ p.b then f |x| else u x := by
  let s := {x : ℝ | |x| ≤ p.b}
  have hs : MeasurableSet s := measurableSet_le continuous_abs.measurable measurable_const
  have h : ContinuousOn (fun x => f |x|) s :=
    hi.comp continuous_abs.continuousOn (fun x hx => ⟨abs_nonneg _,hx⟩)
  classical
  convert h.measurable_piecewise (ho.continuousOn (s := sᶜ)) hs using 1
  ext x
  simp [piecewise,s]

lemma meas_test : Measurable p.test :=
  p.meas_cut p.eqn.continuous (show Continuous (fun x => p.c*poly x) by unfold poly; fun_prop)

lemma meas_slope : Measurable p.slope := by
  have h := p.meas_cut p.cv (show Continuous (fun x => p.c*dpoly x) by unfold dpoly; fun_prop)
  have h' := p.meas_cut p.cv.neg (show Continuous (fun x => p.c*dpoly x) by unfold dpoly; fun_prop)
  classical
  convert Measurable.ite (measurableSet_Iio (a := (0:ℝ))) h' h using 1
  ext x
  simp only [slope,Pi.neg_apply]
  split_ifs <;> rfl
  exact fun x => inferInstanceAs (Decidable (x < 0))

lemma meas_well : Measurable p.well := p.meas_cut p.hV (continuous_const (y := 0))

lemma energy_symm : Function.Even (energy p.test p.slope) := by
  intro x
  simp only [energy,weight,test,slope,abs_neg,neg_sq]
  split_ifs <;> simp [dpoly,poly,mul_pow]

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.meas_cut
#print axioms Manuscript.Enclosure.Patch.meas_test
#print axioms Manuscript.Enclosure.Patch.meas_slope
#print axioms Manuscript.Enclosure.Patch.meas_well
#print axioms Manuscript.Enclosure.Patch.energy_symm
