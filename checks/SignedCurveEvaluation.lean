import checks.SignedTimeTest

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}

lemma SignedCurve.primitive (h : SignedCurve T f d)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x) :
    f t x - f s x = ∫ r in Ioc s t, d r x := by
  have hi : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hd : ContinuousOn (fun r => d r x) (Icc s t) := (h.time.time x).mono hi
  rw [← intervalIntegral.integral_of_le hst]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    ((h.base.time x).mono hi)
    (fun r hr => h.derivative r ⟨hs.trans_lt hr.1,hr.2.trans_le ht⟩ x)
    (hd.intervalIntegrable_of_Icc hst)).symm

theorem SignedCurve.eval (h : SignedCurve T f d)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (μ : SPDE.State) :
    SPDE.eval μ (f t) - SPDE.eval μ (f s) = ∫ r in Ioc s t, SPDE.eval μ (d r) := by
  have hT := hs.trans (hst.trans ht)
  have ht' : t ∈ Icc (0:ℝ) T := ⟨hs.trans hst,ht⟩
  have hs' : s ∈ Icc (0:ℝ) T := ⟨hs,hst.trans ht⟩
  have hd (r) (hr : r ∈ Ioc s t) : constantEnds T d r = d r :=
    constantEnds_eq d ⟨hs.trans hr.1.le,hr.2.trans ht⟩
  have hi (x) : constantEnds T f t x - constantEnds T f s x =
      ∫ r in Ioc s t, constantEnds T d r x := by
    rw [constantEnds_eq _ ht',constantEnds_eq _ hs',h.primitive hs hst ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => (congrFun (hd r hr) x).symm
  have he := (constantEnds_field h.base hT).evaluate (constantEnds_field h.time hT) hi μ
  rw [constantEnds_eq _ ht',constantEnds_eq _ hs'] at he
  exact he.trans (setIntegral_congr_fun measurableSet_Ioc fun r hr => congrArg (SPDE.eval μ) (hd r hr))

end Details

end Manuscript

#print axioms Manuscript.Details.SignedCurve.primitive
#print axioms Manuscript.Details.SignedCurve.eval

