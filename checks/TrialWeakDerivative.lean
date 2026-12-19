import checks.FiniteTrialEnergy

noncomputable section
namespace Manuscript.Enclosure
open Real Set Filter Topology MeasureTheory Function StableHeat StableHeat.Form
open scoped ENNReal NNReal
variable {a b c x t l : ℝ} {f g u v V W : ℝ → ℝ}

namespace Patch
variable (p : Patch)

lemma test_weak : Weak p.test p.slope := by
  intro φ hc hs
  have hd := (contDiff_infty_iff_deriv.mp hc).1
  have hdφ := (contDiff_infty_iff_deriv.mp hc).2.continuous
  have h₁ : Integrable (fun x => deriv φ x*p.test x) := by
    simpa only [smul_eq_mul] using
      (local_of_mem p.test_mem).integrable_smul_left_of_hasCompactSupport hdφ hs.deriv
  have h₂ : Integrable (fun x => φ x*p.slope x) := by
    simpa only [smul_eq_mul] using
      (local_of_mem p.slope_mem).integrable_smul_left_of_hasCompactSupport hc.continuous hs
  let r := fun x => φ x-φ (-x)
  have hr : Continuous r := hc.continuous.sub (hc.continuous.comp continuous_neg)
  have dr (x : ℝ) : HasDerivAt r (deriv φ x+deriv φ (-x)) x := by
    refine ((hd x).hasDerivAt.sub ((hd (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg)).congr_deriv ?_
    ring
  have hi : Integrable (fun x => r x * (p.c*poly x)) := by
    have hp : Continuous (fun x => p.c*poly x) := by unfold poly; fun_prop
    have hm : Integrable (fun x => φ x*(p.c*poly x)) :=
      (hc.continuous.mul hp).integrable_of_hasCompactSupport hs.mul_right
    refine (hm.sub hm.comp_neg).congr (ae_of_all _ fun x => ?_)
    simp [r,poly,sub_mul]
  have hj := folded_integral p.hb (h₁.add h₂)
    (hr.continuousOn.mul p.eqn.continuous) (u := fun x => r x*(p.c*poly x)) ?_
    (by unfold poly; fun_prop) ?_ hi.integrableOn
  · rw [integral_add' h₁ h₂, Pi.mul_apply, Pi.mul_apply,p.splice] at hj
    have hzero : r 0 = 0 := by simp [r]
    rw [hzero,zero_mul,sub_zero,sub_self] at hj
    exact eq_neg_of_add_eq_zero_left hj
  · intro x hx
    obtain ⟨e₁,e₂,e₃,e₄,_⟩ := p.inside (Ioo_subset_Icc_self hx)
    refine ((dr x).mul (p.dg hx)).congr_deriv ?_
    simp only [r,Pi.add_apply,e₁,e₂,e₃,e₄]
    ring
  · intro x hx
    obtain ⟨e₁,e₂,e₃,e₄,_⟩ := p.outside hx
    refine ((dr x).mul (p.outer_equation x).1).congr_deriv ?_
    simp only [r,Pi.add_apply,e₁,e₂,e₃,e₄]
    ring

theorem test_H1 : H1 p.test p.slope :=
  ⟨p.test_mem,p.slope_mem,p.test_weak⟩

end Patch

end Manuscript.Enclosure

#print axioms Manuscript.Enclosure.Patch.test_weak
#print axioms Manuscript.Enclosure.Patch.test_H1
