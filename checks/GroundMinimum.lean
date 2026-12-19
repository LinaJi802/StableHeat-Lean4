import checks.PotentialOnTail

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

theorem flux_lower (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) :
    ∃ R > 0, ∀ z ≥ R,
      0 < Lambda a*(∫ y in Ioi z, G E y) ∧
      Lambda a*(∫ y in Ioi z, G E y) ≤ flux E z ∧ 0 < deriv E.unit z := by
  obtain ⟨_,_,R,hR,hi⟩ := half_potential ha
  refine ⟨R,hR,fun z hz => ?_⟩
  have hp := mul_pos ((gamma_pos ha).trans (Lambda_bounds ha).1) (density_tail_pos E z)
  have hh : Lambda a*(∫ y in Ioi z, G E y) ≤ flux E z := by
    have he := integral_Ioi_of_hasDerivAt_of_tendsto
      (flux_derivative ha E z).continuousAt.continuousWithinAt
      (fun y (_ : y ∈ Ioi z) => flux_derivative ha E y)
      (fluxD_integrable ha E).integrableOn (flux_limit ha E)
    rw [zero_sub] at he
    rw [← integral_const_mul,← neg_neg (flux E z),← he,← integral_neg]
    apply setIntegral_mono_on ((density_integrable E).const_mul _).integrableOn
      (fluxD_integrable ha E).neg.integrableOn measurableSet_Ioi
    intro y hy
    have h := hi y (hz.trans (le_of_lt hy))
    change Lambda a*G E y ≤ -fluxD E y
    rw [fluxD, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [h.2.1,h.2.2]) (G_pos E y).le
  refine ⟨hp,hh,?_⟩
  have h := hp.trans_le hh
  rw [flux_actual ha E] at h
  exact pos_of_mul_pos_right h (exp_pos _).le

theorem flux_odd (E : Geometric.Ground a) : Function.Odd (flux E) := by
  intro x
  simp only [flux,weight,Shooting.Ground.dunit,E.D_eq,E.U_odd x,E.ψ_even x,neg_sq,neg_mul,mul_neg]

lemma eigen_center (E : Geometric.Ground a) (z : ℝ) : E.unit 0 ≤ E.unit z := by
  have ho : E.ψ 0 = 1 := by simp [Shooting.Ground.ψ,Shooting.mirror,Shooting.Ground.g,Shooting.Ground.primitive]
  have hi : 1 ≤ E.ψ z := by
    apply one_le_exp_iff.mpr
    exact intervalIntegral.integral_nonneg (abs_nonneg _)
      (fun t _ => E.bounds.nonneg _ (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (ho.le.trans hi) (denom_pos E).le

theorem ground_minimum (E : Geometric.Ground a) (R : ℝ) (hr : 0 ≤ R) :
    IsLeast (range E.unit) (E.unit 0) ∧
    IsLeast (E.unit '' {z | |z| ≤ R}) (E.unit 0) ∧
    sInf (range E.unit) = sInf (E.unit '' {z | |z| ≤ R}) ∧
    0 < sInf (range E.unit) ∧
    ∃ c > 0, ∀ z, c*K 1 z ≤ G E z := by
  have h₁ : IsLeast (range E.unit) (E.unit 0) :=
    ⟨mem_range_self _,forall_mem_range.mpr (eigen_center E)⟩
  have h₂ : IsLeast (E.unit '' {z | |z| ≤ R}) (E.unit 0) :=
    ⟨⟨0,by simpa using hr,rfl⟩, fun _ h => h₁.2 (image_subset_range _ _ h)⟩
  exact ⟨h₁,h₂,h₁.csInf_eq.trans h₂.csInf_eq.symm,h₁.csInf_eq.symm ▸ E.unit_pos 0,
    _,Both.lowerG_pos E,Both.G_lower E⟩

end Details

end Manuscript

#print axioms Manuscript.Details.flux_lower
#print axioms Manuscript.Details.flux_odd
#print axioms Manuscript.Details.eigen_center
#print axioms Manuscript.Details.ground_minimum

