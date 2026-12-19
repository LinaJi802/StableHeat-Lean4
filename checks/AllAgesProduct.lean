import checks.PairSupermartingale
import checks.StepByDrift
import checks.VariationAfterRestart

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

theorem simultaneous_rates (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L) :
    ∀ᵐ w ∂base a, (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      track a d u f w t - track a d u f w s =
        (∫ r in Ioc s t, testedRate f (evolve a d u r w)) +
          (testedNoise a d u f t w - testedNoise a d u f s w)) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      track a d v g w t - track a d v g w s =
        (∫ r in Ioc s t, testedRate g (evolve a d v r w)) +
          (testedNoise a d v g t w - testedNoise a d v g s w)) ∧
      ∀ t : ℝ, 0 ≤ t → ↑t < pairExit a d u v f g w →
        testedRate f (evolve a d u t w) ≤ L * track a d u f w t ∧
        testedRate g (evolve a d v t w) ≤ L * track a d v g w t := by
  filter_upwards [good ha hd u.1,good ha hd u.2,good ha hd v.1,good ha hd v.2,
    walk_regular ha hd u,walk_regular ha hd v,hu.evolves ha hd,hv.evolves ha hd]
    with w hi hj hk hl hr hs ho hp
  exact ⟨fun _ _ => tested_increment (zero_lt_one.trans ha.1) hd.le hi hj hf,
    fun _ _ => tested_increment (zero_lt_one.trans ha.1) hd.le hk hl hg,
    fun t => rates_before hf hg hr hs (ho t) (hp t)⟩

theorem all_ages_disjoint (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v)
    (hf : Mask f L) (hg : Mask g L) (h : ∀ y, f y*g y = 0) :
    ∀ᵐ w ∂base a, ∀ t : ℝ, 0 < t →
      ContinuousWithinAt (fun r => testedNoise a d u f r w) (Iio t) t ∨
      ContinuousWithinAt (fun r => testedNoise a d v g r w) (Iio t) t := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ =>
    (paired_components ha hd u v hf hg h (Nat.cast_nonneg n)).2.2] with w hw t ht
  obtain ⟨n,hn⟩ := exists_nat_gt t
  obtain ⟨_,_,_,_,_,_,_,_,_,hh,_⟩ := hw n
  exact (hh t ⟨ht,hn.le⟩).2.2

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.simultaneous_rates
#print axioms StableHeat.Cut.Concentration.all_ages_disjoint

