import checks.OscillatorTest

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

theorem action_testing (hV : Form.Bounded V) (hφ : Test φ) (hw : Oscillator g w) :
    (∫ t, oscillatorForm V φ (deriv φ) g w t) = ∫ t, action V φ t * g t := by
  have he := hw.weak (deriv φ) (contDiff_infty_iff_deriv.mp hφ.1).2 hφ.2.deriv
  let b (t : ℝ) := (t^2/8 - 1/4 + V t)*φ t
  have hi : Integrable (fun t => 1/2 * (deriv φ t * w t)) := ((test_flat hφ).deriv.integrable_mul hw.deriv).const_mul (1/2:ℝ)
  have hj : Integrable (fun t => -(1/2) * (deriv (deriv φ) t * g t)) := ((second_mem hφ).integrable_mul hw.base).const_mul (-(1/2):ℝ)
  have hk : Integrable (fun t => b t * g t) := (testing_potential hV hφ).integrable_mul hw.base
  rw [show oscillatorForm V φ (deriv φ) g w =
      fun t => 1/2 * (deriv φ t * w t) + b t * g t by
        ext t; unfold oscillatorForm b; ring,
    show (fun t => action V φ t * g t) =
      fun t => -(1/2) * (deriv (deriv φ) t * g t) + b t * g t by
        ext t; unfold action b; ring]
  dsimp only
  rw [integral_add hi hk,integral_add hj hk,integral_const_mul,integral_const_mul,he]
  ring

theorem action_on_tests (hV : Form.Bounded V) (hφ : Test φ) :
    Schrodinger V ((test_flat hφ).base.toLp φ) ((action_mem hV hφ).toLp _) := by
  refine ⟨φ,deriv φ,(test_flat hφ).base.coeFn_toLp,test_flat hφ,fun g w hw => ?_⟩
  rw [action_testing hV hφ hw]
  apply integral_congr_ae
  filter_upwards [(action_mem hV hφ).coeFn_toLp] with t ht
  rw [ht]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.action_testing
#print axioms Manuscript.Sobolev.action_on_tests

