import checks.OperatorConjugation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

lemma test_flat (hφ : Test φ) : Oscillator φ (deriv φ) := by
  have hc := (contDiff_infty_iff_deriv.mp hφ.1).2.continuous
  exact ⟨hφ.1.continuous.memLp_of_hasCompactSupport hφ.2,
    hc.memLp_of_hasCompactSupport hφ.2.deriv,
    (continuous_id.mul hφ.1.continuous).memLp_of_hasCompactSupport hφ.2.mul_left,
    weak_of_ac (ac_C1 (fun t => (hφ.smooth.diff t).hasDerivAt) hc)
      (ae_of_all _ fun t => (hφ.smooth.diff t).hasDerivAt)⟩

def action (V φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1/2) * deriv (deriv φ) t + (t^2/8 - 1/4 + V t)*φ t

lemma testing_potential (hV : Form.Bounded V) (hφ : Test φ) :
    MemLp (fun t => (t^2/8 - 1/4 + V t)*φ t) 2 volume :=
  (Continuous.mul (by have := hV.continuous; fun_prop) hφ.1.continuous).memLp_of_hasCompactSupport
    hφ.2.mul_left

lemma second_mem (hφ : Test φ) : MemLp (deriv (deriv φ)) 2 volume :=
  (test_flat ⟨(contDiff_infty_iff_deriv.mp hφ.1).2,hφ.2.deriv⟩).deriv

lemma action_mem (hV : Form.Bounded V) (hφ : Test φ) : MemLp (action V φ) 2 volume :=
  ((second_mem hφ).const_mul (-(1/2):ℝ)).add (testing_potential hV hφ)

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.test_flat
#print axioms Manuscript.Sobolev.testing_potential
#print axioms Manuscript.Sobolev.second_mem
#print axioms Manuscript.Sobolev.action_mem

