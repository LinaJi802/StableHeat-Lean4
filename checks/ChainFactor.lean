import StableHeat.Regular.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

/-- Continuous factor in the Laplace functional of a path with finitely many jumps. -/
def factor (c : ℝ) (R : ℝ → ℝ) (t : ℝ) := exp (-c - ∫ s in (0 : ℝ)..t, R s)

theorem factor_int (c : ℝ) {R : ℝ → ℝ} {s T : ℝ} (hs : s ∈ Icc 0 T)
    (h : IntegrableOn R (Ioc 0 T)) :
    IntegrableOn (fun t => factor c R t * R t) (Ioc s T) ∧
      (∫ t in Ioc s T, factor c R t * R t) = factor c R s - factor c R T := by
  have hT := hs.1.trans hs.2
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr h
  have hf := hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hc := isCompact_uIcc.image_of_continuousOn hf.continuousOn
  obtain ⟨b, hb⟩ := hc.bddAbove
  obtain ⟨a, ha⟩ := hc.bddBelow
  have hg : ContDiffOn ℝ 1 (fun x : ℝ => exp (-c - x)) (Icc a b) := by fun_prop
  obtain ⟨K,hK⟩ := hg.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have fac : AbsolutelyContinuousOnInterval (factor c R) 0 T :=
    hK.comp_absolutelyContinuousOnInterval
      (fun x hx => ⟨ha (mem_image_of_mem _ hx),hb (mem_image_of_mem _ hx)⟩) hf
  have sub : uIcc s T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs.2, uIcc_of_le hT]
    exact Icc_subset_Icc hs.1 le_rfl
  have hd := fac.mono sub
  have eq : (fun t => -(deriv (factor c R) t)) =ᵐ[volume.restrict (Ioc s T)]
      (fun t => factor c R t * R t) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hst
    have hx : t ∈ uIcc 0 T := by
      rw [uIcc_of_le hT]
      exact ⟨hs.1.trans hst.1.le,hst.2⟩
    have dx : HasDerivAt (factor c R) (factor c R t * -R t) t :=
      ((ht hx _ left_mem_uIcc).const_sub (-c)).exp
    rw [dx.deriv, mul_neg, neg_neg]
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp
    hd.intervalIntegrable_deriv).neg.congr eq, ?_⟩
  rw [← integral_congr_ae eq, integral_neg, ← intervalIntegral.integral_of_le hs.2,
    hd.integral_deriv_eq_sub, neg_sub]

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.factor_int

