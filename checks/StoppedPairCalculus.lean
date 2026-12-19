import checks.OrthogonalMartingale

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

structure StoppedPair (a d : ℝ) (u v : States) (f g : ℝ → ℝ) (L : ℝ) : Prop where
  first_noise : PureJump a (testedNoise a d u f)
  second_noise : PureJump a (testedNoise a d v g)
  no_common_jump :
    ∀ᵐ w ∂base a, ∀ t : ℝ, 0 < t →
      ContinuousWithinAt (fun r => testedNoise a d u f r w) (Iio t) t ∨
      ContinuousWithinAt (fun r => testedNoise a d v g r w) (Iio t) t
  stopped : IsStoppingTime (flow a) (pairExit a d u v f g)
  first_failure : ∀ᵐ w ∂base a,
    pairExit a d u v f g w = sInf {z : WithTop ℝ | ∃ t : ℝ, z = ↑t ∧ 0 ≤ t ∧
      (localTest f (evolve a d u t w) < net (evolve a d u t w)/2 ∨
       localTest g (evolve a d v t w) < net (evolve a d v t w)/2)}
  at_zero : ∀ᵐ w ∂base a,
    (localTest f (evolve a d u 0 w) < net (evolve a d u 0 w)/2 ∨
      localTest g (evolve a d v 0 w) < net (evolve a d v 0 w)/2) →
        pairExit a d u v f g w = ↑(0:ℝ)
  dynamics :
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
        testedRate g (evolve a d v t w) ≤ L * track a d v g w t
  cross : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    ∀ᵐ w ∂base a,
      Tendsto (fullCross (t-s) (fun r => testedNoise a d u f (s+r) w)
        (fun r => testedNoise a d v g (s+r) w)) atTop (𝓝 0) ∧
      ∀ K, Tendsto (fun n => shiftedBracket a d u v f g s t K n w) atTop (𝓝 0)
  product :
    Supermartingale (fun r : ℝ≥0 => pairProduct a d u v f g L r)
      (HalfLine.shorten (flow a)) (base a) ∧
    ∀ t, 0 ≤ t → 0 ≤ᵐ[base a] pairProduct a d u v f g L t

theorem stopped_pair (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0) : StoppedPair a d u v f g L := by
  refine ⟨pure_jump_noise ha hd u hf,pure_jump_noise ha hd v hg,
    all_ages_disjoint ha hd u v hf hg h,pair_stops a d u v hf hg,?_,?_,
    simultaneous_rates ha hd hu hv hf hg,fun _ _ => shifted_components ha hd u v hf hg h,
    pair_supermartingale ha hd hu hv hf hg h⟩
  · filter_upwards [walk_regular ha hd u,walk_regular ha hd v] with w hx hy
    exact pair_exit_exact hf hg hx hy
  filter_upwards [walk_regular ha hd u,walk_regular ha hd v] with w hx hy
  exact immediate_exit hf hg hx hy

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.stopped_pair

