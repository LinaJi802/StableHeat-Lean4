import checks.EigenFlux

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat Geometric
variable {a : ℝ}

theorem half_potential (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ C > 0, ∃ R > 0, ∀ y ≥ R,
      0 ≤ W a y ∧ W a y ≤ C * exp (-(3*(a-1)/8)*y^2) ∧
      C * exp (-(3*(a-1)/8)*y^2) ≤ Lambda a/2 := by
  obtain ⟨_,_,B,hB,_,_,he⟩ := profile_38 ha
  let C := a*B^(a-1)
  have hp := zero_lt_one.trans ha.1
  have hm := sub_pos.mpr ha.1
  have hC : 0 < C := by unfold C; positivity
  have hl := (gamma_pos ha).trans (Lambda_bounds ha).1
  have hd : -(3*(a-1)/8) < 0 := by linarith
  have hv : Tendsto (fun y : ℝ => C*exp (-(3*(a-1)/8)*y^2)) atTop (𝓝 0) := by
    have hi := (tendsto_pow_atTop (α := ℝ) (by decide : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg hd
    simpa only [mul_zero,comp_def] using! (Real.tendsto_exp_atBot.comp hi).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hv.eventually (ge_mem_nhds (half_pos hl)))
  refine ⟨C,hC,max R 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro y hy
  have hf := (spectral.1 a ha).positive y
  refine ⟨mul_nonneg hp.le (rpow_nonneg hf.le _),?_,hR y ((le_max_left _ _).trans hy)⟩
  refine (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hf.le (he y).2.1 hm.le) hp.le).trans_eq ?_
  rw [mul_rpow hB.le (exp_pos _).le,← exp_mul,
    show -(3/8)*y^2*(a-1) = -(3*(a-1)/8)*y^2 by ring]
  unfold C
  ring

theorem flux_tail (ha : a ∈ Ioo (1:ℝ) 2) (E : Geometric.Ground a) (z : ℝ) :
    flux E z = 2 * ∫ y in Ioi z, (Lambda a - W a y)*G E y := by
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    (flux_derivative ha E z).continuousAt.continuousWithinAt
    (fun y (_ : y ∈ Ioi z) => flux_derivative ha E y)
    (fluxD_integrable ha E).integrableOn (flux_limit ha E)
  rw [zero_sub] at he
  rw [← integral_const_mul,← neg_neg (flux E z), ← he,← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  unfold fluxD
  ring

theorem density_tail_pos (E : Geometric.Ground a) (z : ℝ) :
    0 < ∫ y in Ioi z, G E y := by
  rw [integral_pos_iff_support_of_nonneg (fun y => (G_pos E y).le)
    (density_integrable E).integrableOn]
  have hs : support (G E) = univ := eq_univ_of_forall fun y => (G_pos E y).ne'
  rw [hs, Measure.restrict_apply_univ]
  exact isOpen_Ioi.measure_pos volume (nonempty_Ioi)

end Details

end Manuscript

#print axioms Manuscript.Details.half_potential
#print axioms Manuscript.Details.flux_tail
#print axioms Manuscript.Details.density_tail_pos

