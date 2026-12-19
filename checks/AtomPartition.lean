import checks.DistinctCells

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {ι : Type*} {F : ℝ → ℝ → ℝ} {p : ι → ℝ} {E : Finset ι}

lemma term_nn (hF : Fine s t F) (hr : r ∈ Ioc s t) (n) : 0 ≤ termAt F n s t r :=
  hF _ _ (cells n hr).1.1 ((cell_left hr n).le.trans (bounds n hr).2.2.1)
    (cells n hr).2.2

lemma finite_lower (hst : s ≤ t) (hF : Fine s t F) (p : ι → ℝ) {g : ι → ℝ}
    (hE : ∀ i ∈ E, p i ∈ Ioc s t) (hp : Set.InjOn p (↑E : Set ι))
    (hl : ∀ i ∈ E, Tendsto (fun n => termAt F n s t (p i)) atTop (𝓝 (g i))) :
    (∑ i ∈ E, ENNReal.ofReal (g i)) ≤
      liminf (fun n => ENNReal.ofReal (splitSum F n s t)) atTop := by
  have hh := tendsto_finsetSum (f := fun i n => ENNReal.ofReal (termAt F n s t (p i)))
    (a := fun i => ENNReal.ofReal (g i)) E
    (fun i hi => (ENNReal.continuous_ofReal.tendsto _).comp (hl i hi))
  refine hh.liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  filter_upwards [isolate hE hp] with n hn
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => term_nn hF (hE i hi) n)]
  exact ENNReal.ofReal_le_ofReal (distinct_bound hst hF hE hn)

lemma distinct_marks {ν : Measure Mark} (hs : SimpleMarks ν) {p q : Mark}
    (hp : ν {p} ≠ 0) (hq : ν {q} ≠ 0) (he : p.1 = q.1) : p = q := by
  have hv := congrArg (fun m : Measure Mark => m {q}) (hs.level_eq hp)
  simp only [Measure.restrict_apply (measurableSet_singleton q),
    inter_eq_left.mpr (show ({q} : Set Mark) ⊆ Cloud.level p.1 from
      singleton_subset_iff.mpr he.symm)] at hv
  by_contra h
  exact hq (hv.trans (by simp [h]))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.finite_lower
#print axioms StableHeat.Growth.Sampling.Quadratic.distinct_marks

