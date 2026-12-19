import checks.DoubleWeakDerivative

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

lemma lift_first (hf : LocallyIntegrable f volume) (hv : LocallyIntegrable v volume)
    (hd : SecondWeak f h) (hw : Weak v h) {b : ℝ → ℝ}
    (hb : Test b) (hm : (∫ t, b t) = 1) :
    ∃ c : ℝ, Weak f (fun t => v t - c) := by
  let c := (∫ x, deriv b x * f x) + (∫ x, b x * v x)
  refine ⟨c,fun φ hc hs => ?_⟩
  have hφ : Test φ := ⟨hc,hs⟩
  obtain ⟨ht,hz,he⟩ := center_test hb hm hφ
  have hu := zero_average hd hw ht hz
  rw [he] at hu
  simp only [sub_mul,mul_assoc] at hu
  rw [integral_sub (test_lint hf (test_prime hφ)) ((test_lint hf (test_prime hb)).const_mul _),
    integral_sub (test_lint hv hφ) ((test_lint hv hb).const_mul _),
    integral_const_mul,integral_const_mul] at hu
  simp_rw [mul_sub]
  rw [integral_sub (test_lint hv hφ)
    ((hc.continuous.integrable_of_hasCompactSupport hs).mul_const c),integral_mul_const]
  unfold c
  linarith only [hu]

theorem second_representative (hf : LocallyIntegrable f volume)
    (hh : LocallyIntegrable h volume) (hd : SecondWeak f h) :
    ∃ r s, LocalAC r ∧ LocalAC s ∧ f =ᵐ[volume] r ∧
      (∀ᵐ t, HasDerivAt r (s t) t) ∧ ∀ᵐ t, HasDerivAt s (h t) t := by
  obtain ⟨v,ha,hv⟩ := ac_primitive hh
  let B : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  obtain ⟨c,hc⟩ := lift_first hf ha.continuous.locallyIntegrable hd (weak_of_ac ha hv)
    (b := B.normed volume) ⟨B.contDiff_normed,B.hasCompactSupport_normed⟩ B.integral_normed
  have hs : LocalAC (fun t => v t - c) := fun R hR =>
    (ha R hR).sub (contDiff_const.contDiffOn.absolutelyContinuousOnInterval)
  obtain ⟨r,hr,hr',he⟩ := representative hf hs.continuous.locallyIntegrable hc
  refine ⟨r,_,hr,hs,he,hr',?_⟩
  filter_upwards [hv] with t ht
  exact ht.sub_const _

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.lift_first
#print axioms Manuscript.Sobolev.second_representative

