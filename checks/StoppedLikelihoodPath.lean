import checks.ContactProbability
import checks.ClockBarrier


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

namespace LogSample

def ratio (l : ℝ) (S : LogSample) (t : ℝ) := exp (S.R (min t (S.stop l)))

lemma silent {S : LogSample} (hg : S.Good l C) (he : S.stop l ≤ l/2) :
    (∀ t, ratio l S t = 1) ∧ (∀ f : ℝ → ℝ, acc l (S.stop l) f = 0) ∧
    S.total l = 0 ∧ S.vr l = 0 ∧ S.vg l = 0 ∧ S.mr l = 0 ∧ S.mg l = 0 := by
  have ha (f : ℝ → ℝ) : acc l (S.stop l) f = 0 := by
    rw [acc,Ioc_eq_empty_of_le he,setIntegral_empty]
  refine ⟨fun t => ?_,ha,ha _,ha _,ha _,?_,?_⟩
  · rw [ratio,hg.law.quiet _ ((min_le_right _ _).trans he),exp_zero]
  · rw [mr,hg.law.quiet _ he,ha,sub_zero]
  · rw [mg,max_eq_left he,ha,sub_self,sub_zero]

lemma ratio_bound {S : LogSample} (hg : S.Good l C) (ht : 0 ≤ t) :
    ratio l S t ∈ Ioc 0 (exp (t/4)) := by
  have hs : min t (S.stop l) ∈ Icc 0 (S.stop l) :=
    ⟨le_min ht hg.horizon.1,min_le_right _ _⟩
  exact ⟨exp_pos _,(hg.law.gstops.2.2.1 _ hs).2.trans
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))⟩

def hitR (l : ℝ) (S : LogSample) :=
  ∃ u ∈ Icc (l/2) (S.stop l), u/4 ≤ S.R u

def hitJ (l : ℝ) (S : LogSample) :=
  ∃ u ∈ Icc (l/2) (S.stop l), u < S.E ∧ 9*u ≤ acc l u S.cost

lemma contact_r {S : LogSample} (hg : S.Good l C) (hr : hitR l S) :
    l/2 ≤ S.stop l ∧ S.R (S.stop l) = S.stop l/4 ∧ 3/32*l ≤ S.mr l := by
  obtain ⟨u,hu,h⟩ := hr
  rcases hu.2.eq_or_lt with h'|h'
  · subst u
    have he := h.antisymm (exp_le_exp.mp hg.exp_le)
    exact ⟨hu.1,he.symm,by linarith only [hg.estimates.2.1,he,hu.1]⟩
  exact (not_le.mpr (hg.law.gstops.2.1 u ⟨hu.1,h'⟩).2 h).elim

lemma contact_j {S : LogSample} (hg : S.Good l C) (hr : hitJ l S) :
    log (S.G (l/2)) < -l/10 ∨ S.mg l < -l/10 := by
  obtain ⟨u,hu,he,h⟩ := hr
  rcases hu.2.eq_or_lt with h'|h'
  · subst u
    have hi := hg.law.regular.mono_set (Ioc_subset_Ioc_right he.le)
    by_contra! hn
    have hh := S.boundary_lower hg.law.large.le hg.positive hu.1 hg.drift hi
      (hg.budget.antisymm h) hn.1 hn.2
    exact (hg.ceiling _ ⟨hu.1,he⟩).not_ge (hh.2.trans hh.1)
  exact (not_le.mpr (hg.law.gstops.2.1 u ⟨hu.1,h'⟩).1 h).elim

end LogSample

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.LogSample.silent
#print axioms StableHeat.Growth.Sampling.LogSample.ratio_bound
#print axioms StableHeat.Growth.Sampling.LogSample.contact_r
#print axioms StableHeat.Growth.Sampling.LogSample.contact_j

