import checks.WeakOperatorEquivalence
import checks.LowestWeakMode

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space}
open StableHeat.Gap
variable {l a : ℝ} {p q : graph}

lemma potential_bound (ha : a ∈ Ioo (1:ℝ) 2) : Form.Bounded (StableHeat.W a) := by
  rw [W_eq ha]
  exact Form.profile_bounded _ (Shooting.canonical_even ha)

lemma potential_even (ha : a ∈ Ioo (1:ℝ) 2) : Function.Even (StableHeat.W a) := by
  rw [W_eq ha]
  exact (Shooting.canonical a ha).W_even (Shooting.canonical_even ha)

lemma potential_pos (ha : a ∈ Ioo (1:ℝ) 2) (t : ℝ) : 0 < StableHeat.W a t := by
  rw [W_eq ha]
  exact (Shooting.canonical a ha).W_pos t

/-- The nonnegative self-adjoint operator on Gaussian L² associated with the form. -/
def K (ha : a ∈ Ioo (1:ℝ) 2) := operator (potential_bound ha)

theorem K_selfadjoint (ha : a ∈ Ioo (1:ℝ) 2) : IsSelfAdjoint (K ha) :=
  operator_selfadjoint _ (fun t => (potential_pos ha t).le)

theorem K_test (ha : a ∈ Ioo (1:ℝ) 2) (hp : Test φ) :
    ∃ x y : Space, (x,y) ∈ (K ha).graph ∧ ⇑x =ᵐ[m] φ ∧
      ⇑y =ᵐ[m] Details.killed a φ := by
  refine ⟨entry (test_mem hp), testAction (potential_bound ha) hp, ?_,
    entry_ae _,testAction_eq _ hp⟩
  rw [K,operator_graph]
  exact test_relation _ hp

theorem K_spectrum (ha : a ∈ Ioo (1:ℝ) 2) :
    pointSpectrum (K ha) = Scales.eigenvalues a (StableHeat.F a) := by
  rw [K,pointSpectrum_eq,Scales.spectrum_eq]

theorem K_eigenvalues (ha : a ∈ Ioo (1:ℝ) 2) :
    IsLeast (pointSpectrum (K ha)) (Lambda a) ∧
      IsLeast (pointSpectrum (K ha) ∩ Ioi (Lambda a)) (StableHeat.p a) := by
  constructor
  · rw [K_spectrum,← lambda_agrees ha]
    exact Scales.least_weak ha
  rw [K,pointSpectrum_eq]
  exact Gap.next_eigenvalue ha

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.K
#print axioms Manuscript.Sobolev.K_selfadjoint
#print axioms Manuscript.Sobolev.K_test
#print axioms Manuscript.Sobolev.K_spectrum
#print axioms Manuscript.Sobolev.K_eigenvalues

