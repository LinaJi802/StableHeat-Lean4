import checks.SignedCurveIntegral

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

def trimTime (T r : ℝ) := min (max r 0) T

lemma trim_mem (hT : 0 ≤ T) (r) : trimTime T r ∈ Icc (0:ℝ) T :=
  ⟨le_min (le_max_right _ _) hT,min_le_right _ _⟩

lemma trim_eq (h : r ∈ Icc (0:ℝ) T) : trimTime T r = r := by
  rw [trimTime,max_eq_left h.1,min_eq_left h.2]

lemma trim_cont (T) : Continuous (trimTime T) := by unfold trimTime; fun_prop

lemma SignedCurve.lip_le (h : SignedCurve T f d)
    (hb : ∀ r ∈ Icc (0:ℝ) T, ∀ x, |d r x| ≤ B)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (μ : SPDE.State) :
    |SPDE.eval μ (f t) - SPDE.eval μ (f s)| ≤ (t-s)*(B*mass μ) := by
  obtain ⟨C,_,hc⟩ := h.base.bound
  have hh := (h.shift hc).lipschitz hb hs hst ht μ
  rwa [eval_plusTest h.base ⟨hs.trans hst,ht⟩,eval_plusTest h.base ⟨hs,hst.trans ht⟩,
    add_sub_add_right_eq_sub] at hh

lemma SignedCurve.lip (h : SignedCurve T f d)
    (hb : ∀ r ∈ Icc (0:ℝ) T, ∀ x, |d r x| ≤ B)
    (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (μ : SPDE.State) :
    |SPDE.eval μ (f t) - SPDE.eval μ (f s)| ≤ |t-s| * (B*mass μ) := by
  rcases le_total s t with hst|hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h.lip_le hb hs.1 hst ht.2 μ
  rw [abs_sub_comm,abs_sub_comm t,abs_of_nonneg (sub_nonneg.mpr hst)]
  exact h.lip_le hb ht.1 hst hs.2 μ

end Details

end Manuscript

#print axioms Manuscript.Details.trim_mem
#print axioms Manuscript.Details.trim_eq
#print axioms Manuscript.Details.trim_cont
#print axioms Manuscript.Details.SignedCurve.lip_le
#print axioms Manuscript.Details.SignedCurve.lip

