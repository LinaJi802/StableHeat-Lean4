import checks.MaskNoisePace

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

theorem paired_components (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v)
    (hf : Mask f L) (hg : Mask g L) (h : ∀ y, f y*g y = 0) (ht : 0 ≤ T) :
    Martingale (fun t : ℝ≥0 => testedNoise a d u f t) (HalfLine.shorten (flow a)) (base a) ∧
    Martingale (fun t : ℝ≥0 => testedNoise a d v g t) (HalfLine.shorten (flow a)) (base a) ∧
    ∀ᵐ w ∂base a, ∃ S S', Paced T (buffer a d u T L w) (track a d u f w) S ∧
      Paced T (buffer a d v T L w) (track a d v g w) S' ∧ Disjoint S S' ∧
      (∃ R, Paced T R (fun r => testedNoise a d u f r w) S) ∧
      (∃ R, Paced T R (fun r => testedNoise a d v g r w) S') ∧
      (∃ R, Paced T R (fun r => testedDrift a d u f r w) ∅) ∧
      (∃ R, Paced T R (fun r => testedDrift a d v g r w) ∅) ∧
      (∀ t ∈ Ioc 0 T,
        ContinuousWithinAt (fun r => testedDrift a d u f r w) (Iio t) t ∧
        ContinuousWithinAt (fun r => testedDrift a d v g r w) (Iio t) t ∧
        (ContinuousWithinAt (fun r => testedNoise a d u f r w) (Iio t) t ∨
         ContinuousWithinAt (fun r => testedNoise a d v g r w) (Iio t) t)) ∧
      (∀ K, Tendsto (crossSum T K (fun r => testedNoise a d u f r w)
        (fun r => testedNoise a d v g r w)) atTop (𝓝 0)) := by
  refine ⟨tested_martingale ha hd u hf,tested_martingale ha hd v hg,?_⟩
  filter_upwards [paired_pace ha hd u v hf hg h ht,
    good ha hd u.1,good ha hd u.2,good ha hd v.1,good ha hd v.2] with w hw hi hj hk hl
  obtain ⟨S,S',hy,hz,hS⟩ := hw
  obtain ⟨_,hu⟩ := noise_paced ha hd hi hj hf hy
  obtain ⟨_,hv⟩ := noise_paced ha hd hk hl hg hz
  exact ⟨S,S',hy,hz,hS,⟨_,hu⟩,⟨_,hv⟩,
    drift_paced ha hd hi hj hf T,drift_paced ha hd hk hl hg T,fun _ hr =>
    ⟨drift_continuous ha hd hi hj hf hr,drift_continuous ha hd hk hl hg hr,
      no_joint_jump hu hv hS hr⟩,hu.cross hv ht hS⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.paired_components

