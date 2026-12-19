import checks.UniquenessFixedTests
import checks.CertificateByPairing
import checks.JointLimitProof
import checks.ZeroByConditioning

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

open StableHeat SPDE Restart

theorem proposition27_by_fixed_tests : Proposition27.{u} := by
  intro a h hl μ Ω m P hP 𝓕 N hn X Y v w hx hy
  have hu := (Manuscript.dynamics_iff hn h).mp hx
  have hv := (Manuscript.dynamics_iff hn h).mp hy
  rw [show Λ a = Lambda a from Projection.raw_lambda h] at hl
  filter_upwards [Details.fixed_unique h hl μ (bundle hn).extend.toNoise hu hv] with z hz t
  simpa only [Real.toNNReal_coe] using hz t t.coe_nonneg


theorem main_by_fixed_tests : Manuscript.Theorem12.{u} := by
  obtain ⟨c,hc,_⟩ := crossing_by_pairing
  have ha := hc.domain
  have hl : 1.91668358684080516 < c := by
    rw [show (1.91668358684080516:ℝ) = lower by norm_num [lower]]; exact hc.bracket.1
  have hr : c < 1.91668358684080517 := by
    rw [show (1.91668358684080517:ℝ) = upper by norm_num [upper]]; exact hc.bracket.2
  have eqn {a : ℝ} (h : a ∈ Ioo (1:ℝ) 2) : Manuscript.Λ a = Lambda a :=
    Projection.raw_lambda h
  refine ⟨Projection.continuous_by_trial.congr (fun _ h => eqn h),?_,c,ha,(eqn ha).trans hc.at_c,?_,hl,hr,?_,?_,?_⟩
  · intro a h b k hab
    rw [eqn h,eqn k]
    exact Projection.strict_by_trial h k hab
  · intro a h hk
    exact hc.unique a h ((eqn h).symm.trans hk)
  · intro a h₁ h₂ μ
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨h₁,h₂.trans_lt ha.2⟩
    exact @proposition27_by_fixed_tests.{u} a h (((hc.left a h).mpr h₂).trans_eq (eqn h).symm) μ
  · intro a h₁ h₂ μ hm
    have h : a ∈ Ioo (1:ℝ) 2 := ⟨ha.1.trans h₁,h₂⟩
    have hb : Manuscript.Λ a < 1 := (eqn h).trans_lt ((hc.right a h).mpr h₁)
    have hμ : μ ≠ 0 := fun h' => (hm.trans_eq (eval_one μ)).ne' ((mass_zero _).mpr h')
    exact proposition44_by_joint_limit a h hb μ hμ
  exact zero_by_conditioning

end Manuscript

#print axioms Manuscript.proposition27_by_fixed_tests
#print axioms Manuscript.main_by_fixed_tests

