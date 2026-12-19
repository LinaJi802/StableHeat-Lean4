import checks.BracketSplit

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

lemma shift_drift (hs : 0 ≤ s) (ht : s ≤ t) (h : Paced t R D ∅) :
    Paced (t-s) R (fun r => D (s+r)) ∅ := by
  simpa only [Finset.image_empty] using shift_paced hs ht h

set_option maxHeartbeats 900000 in
theorem shifted_components (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (u v)
    (hf : Mask f L) (hg : Mask g L) (h : ∀ y, f y*g y = 0) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ w ∂base a,
      Tendsto (fullCross (t-s) (fun r => testedNoise a d u f (s+r) w)
        (fun r => testedNoise a d v g (s+r) w)) atTop (𝓝 0) ∧
      ∀ K, Tendsto (fun n => shiftedBracket a d u v f g s t K n w) atTop (𝓝 0) := by
  filter_upwards [(paired_components ha hd u v hf hg h (hs.trans ht)).2.2] with w hw
  obtain ⟨S,S',_,_,hdj,⟨_,hF⟩,⟨_,hG⟩,⟨_,hD⟩,⟨_,hE⟩,_⟩ := hw
  have h₁ := shift_paced hs ht hF
  have h₂ := shift_paced hs ht hG
  have h₃ := shift_disjoint hdj s
  refine ⟨full_cross_zero h₁ h₂ (sub_nonneg.mpr ht) h₃,fun K => ?_⟩
  have he := split_vanish
    (U := fun r => track a d u f w (s+r)) (V := fun r => track a d v g w (s+r))
    (D := fun r => testedDrift a d u f (s+r) w)
    (E := fun r => testedDrift a d v g (s+r) w)
    (F := fun r => testedNoise a d u f (s+r) w)
    (G := fun r => testedNoise a d v g (s+r) w)
    (x := track a d u f w 0) (y := track a d v g w 0)
    (fun r => track_components a d u f w (s+r))
    (fun r => track_components a d v g w (s+r))
    (shift_drift hs ht hD) (shift_drift hs ht hE) h₁ h₂ (sub_nonneg.mpr ht) h₃ K
  exact he.congr fun n => (shift_eq a d u v f g s t K n w).symm

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.shift_drift
#print axioms StableHeat.Cut.Concentration.shifted_components

