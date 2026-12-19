import checks.TestSubspace
import checks.GaussianByParts

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
lemma pair_inner (p q : Pair) :
    inner ℝ p q = inner ℝ p.fst q.fst + inner ℝ p.snd q.snd := rfl

lemma weak_gaussian_equation {x y : Space} (hφ : Test φ) :
    inner ℝ (corePair hφ).fst x + inner ℝ (corePair hφ).snd y =
    Z * ((∫ t, deriv φ t * (weight t * y t)) + ∫ t, φ t * (weight t * x t)) := by
  change inner ℝ (entry (test_mem hφ)) x + inner ℝ (entry (test_dmem hφ)) y = _
  rw [scalar (entry_ae (test_mem hφ)) .rfl,scalar (entry_ae (test_dmem hφ)) .rfl,
    gaussian_integral,gaussian_integral,← mul_add]
  simp_rw [mul_left_comm (weight _) (φ _),mul_left_comm (weight _) (deriv φ _)]
  rw [add_comm]

theorem polar_iff (z : Pair) :
    z ∈ coreᗮ ↔ Weak (fun t => weight t * z.snd t) (fun t => weight t * z.fst t) := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hz φ hφ hc
    have hp : Test φ := ⟨hφ,hc⟩
    have e := hz _ (show corePair hp ∈ core from corePair_mem hp)
    rw [pair_inner,weak_gaussian_equation hp,mul_eq_zero] at e
    exact eq_neg_of_add_eq_zero_left (e.resolve_left Z_pos.ne')
  intro hw u hu
  obtain ⟨φ,hφ,h₁,h₂⟩ := (show inCore u from hu)
  rw [pair_inner,scalar h₁ .rfl,scalar h₂ .rfl,
    gaussian_integral,gaussian_integral,← mul_add]
  simp_rw [mul_left_comm (weight _) (φ _),mul_left_comm (weight _) (deriv φ _)]
  rw [hw _ hφ.1 hφ.2,add_neg_cancel,mul_zero]

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.weak_gaussian_equation
#print axioms Manuscript.Sobolev.polar_iff

