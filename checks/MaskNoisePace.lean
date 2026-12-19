import checks.DriftIsContinuous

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

lemma drift_paced (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L) (T) :
    ∃ R, Paced T R (fun t => testedDrift a d u f t w) ∅ := by
  obtain ⟨_,h₁⟩ := primitive_paced ha hd hi hf T
  obtain ⟨_,h₂⟩ := primitive_paced ha hd hj hf T
  have he := h₁.sub h₂
  rw [Finset.union_empty] at he
  exact ⟨_,he⟩

lemma noise_paced (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L)
    (h : Paced T R (track a d u f w) S) :
    ∃ R', Paced T R' (fun t => testedNoise a d u f t w) S := by
  obtain ⟨_,he⟩ := drift_paced ha hd hi hj hf T
  have hm := (h.sub (paced_flat T (track a d u f w 0))).sub he
  rw [Finset.union_empty,Finset.union_empty] at hm
  have hx : (fun t => testedNoise a d u f t w) =
      (fun t => track a d u f w t - track a d u f w 0 - testedDrift a d u f t w) := by
    funext t
    linarith only [track_components a d u f w t]
  rw [hx]
  exact ⟨_,hm⟩

lemma drift_continuous (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L)
    (ht : t ∈ Ioc 0 T) :
    ContinuousWithinAt (fun r => testedDrift a d u f r w) (Iio t) t := by
  obtain ⟨_,he⟩ := drift_paced ha hd hi hj hf T
  exact continuous_off he ht (Finset.notMem_empty _)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.drift_paced
#print axioms StableHeat.Cut.Concentration.noise_paced
#print axioms StableHeat.Cut.Concentration.drift_continuous

