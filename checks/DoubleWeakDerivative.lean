import checks.CompactShiftedBall
import checks.OscillatorAction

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

def SecondWeak (f h : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Test φ → (∫ t, deriv (deriv φ) t * f t) = ∫ t, φ t * h t

lemma ac_primitive (hh : LocallyIntegrable h volume) :
    ∃ g : ℝ → ℝ, LocalAC g ∧ ∀ᵐ t, HasDerivAt g (h t) t := by
  refine ⟨fun x => ∫ t in (0:ℝ)..x, h t,?_,
    (_root_.LocallyIntegrable.ae_hasDerivAt_integral hh).mono fun _ ht => ht 0⟩
  intro R hR
  have hi : IntervalIntegrable h volume (-R) R :=
    intervalIntegrable_iff.mpr ((hh.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  exact hi.absolutelyContinuousOnInterval_intervalIntegral
    (by rw [uIcc_of_le (by linarith)]; exact ⟨by linarith,hR⟩)

lemma zero_average (hd : SecondWeak f h) (hv : Weak v h)
    (hφ : Test φ) (hz : (∫ t, φ t) = 0) :
    (∫ t, deriv φ t * f t) + (∫ t, φ t * v t) = 0 := by
  obtain ⟨ψ,hc,hs,he⟩ := compact_primitive hφ.1 hφ.2 hz
  rw [← he,hd ψ ⟨hc,hs⟩,hv ψ hc hs,add_neg_cancel]

lemma test_lint (hf : LocallyIntegrable f volume) (hφ : Test φ) :
    Integrable (fun x => φ x * f x) := by
  simpa only [smul_eq_mul] using
    hf.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2

lemma test_prime (hφ : Test φ) : Test (deriv φ) :=
  ⟨(contDiff_infty_iff_deriv.mp hφ.1).2,hφ.2.deriv⟩

lemma center_test {b : ℝ → ℝ} (hb : Test b) (hm : (∫ t, b t) = 1)
    (hφ : Test φ) :
    Test (fun t => φ t - (∫ x, φ x) * b t) ∧ (∫ t, φ t - (∫ x, φ x) * b t) = 0 ∧
    deriv (fun t => φ t - (∫ x, φ x) * b t) =
      fun t => deriv φ t - (∫ x, φ x) * deriv b t := by
  refine ⟨⟨hφ.1.sub (contDiff_const.mul hb.1),hφ.2.sub
    (hb.2.mul_left (f := fun _ => (∫ x, φ x)))⟩,?_,?_⟩
  · rw [integral_sub (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2)
      ((hb.1.continuous.integrable_of_hasCompactSupport hb.2).const_mul _),
      integral_const_mul,hm,mul_one,sub_self]
  exact funext fun t => ((hφ.smooth.diff t).hasDerivAt.sub
    ((hb.smooth.diff t).hasDerivAt.const_mul (∫ x, φ x))).deriv

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.SecondWeak
#print axioms Manuscript.Sobolev.ac_primitive
#print axioms Manuscript.Sobolev.zero_average
#print axioms Manuscript.Sobolev.test_lint
#print axioms Manuscript.Sobolev.test_prime
#print axioms Manuscript.Sobolev.center_test

