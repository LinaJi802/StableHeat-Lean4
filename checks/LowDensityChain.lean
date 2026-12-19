import checks.InfiniteGapNorm

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a s y b τ : ℝ} {μ : State} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}

/-- Lines 811–820. Every positive threshold is allowed at a fixed
density point, including in the endpoint event (0,b]. -/
theorem low_chain (h : SPDE.Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : DensityPoint P X u s y) (hb : 0 < b) :
    let V := ∫ ω in {ω | 0 < u s ω y}, exp (-(b⁻¹*u s ω y)) ∂P
    let D := transform (diracTest a b⁻¹ s y) μ - transform (infiniteTest a s y) μ
    exp (-1) * P.real {ω | 0 < u s ω y ∧ u s ω y ≤ b} ≤ V ∧
    V = (∫ ω, exp (-(b⁻¹*u s ω y)) ∂P) - P.real {ω | u s ω y = 0} ∧
    V = D ∧ D ≤ mass μ * gapNorm a b⁻¹ s := by
  intro V D
  have hL := inv_pos.mpr hb
  have e := laplace_above_zero h ha hd hL.le
  refine ⟨?_,?_,e,?_⟩
  · have hi := density_exp_int h hL.le s y
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    refine (integral_mono_ae (integrable_const _) hi.integrableOn ?_).trans
      (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => (exp_pos _).le)
        (ae_of_all _ fun _ hω => hω.1))
    have hm := h.predictable.sample s y
    have hA : MeasurableSet {ω | 0 < u s ω y ∧ u s ω y ≤ b} :=
      (measurableSet_lt (measurable_const (a := (0:ℝ))) hm).inter
        (measurableSet_le hm (measurable_const (a := b)))
    filter_upwards [ae_restrict_mem hA] with ω hω
    exact exp_le_exp.mpr (neg_le_neg ((inv_mul_le_iff₀ hb).mpr (by simpa using hω.2)))
  · rw [h.point_laplace ha hd hL.le,(atom_limit h ha hd).2]
    exact e
  · rw [mul_comm]
    exact transform_gap μ (dirac_data ha hL.le hd.1 y) (top_data ha hd.1 y)
      (fun x => dirac_le_infinite ha hL.le hd.1 x y)
      (fun x => gap_dominates ha hL hd.1 x y)

end Details

end Manuscript

#print axioms Manuscript.Details.low_chain

