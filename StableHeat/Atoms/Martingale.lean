import StableHeat.Atoms.Passage

/-! Jump formula for the closed martingale of any integrable
compensated Poisson integral in the approximation graph. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {D : Set ℝ} {p : Mark} {ν : Measure Mark} {f : Mark → ℝ}
open SPDE Joint

theorem IsIntegral.jump (hi : IsIntegral N b 0 T F X) (hf : Known ℱ F) (hT : 0 ≤ T) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioo (0:ℝ) T, ∀ d : ℝ, Across (fun r => P[X | ℱ r] w) t d →
      d = ∫ p in Cloud.level t, F w p ∂N.N w := by
  obtain ⟨h⟩ := hi
  obtain ⟨k,hk,he⟩ := h.uniform hT
  filter_upwards [he,N.simple_marks,h.at_atoms hf,ae_all_iff.mpr fun n =>
    (h.simple n).ordinary] with w hw hs hlim hraw t ht d hd
  have hp := fun n => prefix_jump (F := h.H (k n)) N (hraw (k n)).1 (hraw (k n)).2.1 t
  exact hd.limit (Z := fun n r => prefixValue N (h.H (k n)) r w) ht hp
    (hs.slice_limit (fun p h' => (hlim p h').comp hk) t) hw

/-- The formula can be used on a random interval, with no assertion
outside the interval where the two martingales agree. -/
theorem IsIntegral.local_jump (hi : IsIntegral N b 0 T F X) (hf : Known ℱ F) (hT : 0 ≤ T)
    {I : ℝ → Ω → ℝ} {σ : Ω → ℝ} (hσ : ∀ w, σ w ≤ T)
    (he : ∀ r ∈ Icc (0:ℝ) T, ∀ᵐ w ∂P, r ≤ σ w → I r w = P[X | ℱ r] w) :
    ∀ᵐ w ∂P, ∀ t ∈ Ioo 0 (σ w), ∀ d : ℝ, Across (fun r => I r w) t d →
      d = ∫ p in Cloud.level t, F w p ∂N.N w := by
  have ha : ∀ᵐ w ∂P, ∀ r ∈ clockGrid T, r ≤ σ w → I r w = P[X | ℱ r] w :=
    (ae_ball_iff (grid_count T)).mpr fun r hr => he r (grid_times hT hr)
  filter_upwards [ha,hi.jump hf hT] with w hw hj t ht d hd
  have ht' : t ∈ Ioo 0 T := ⟨ht.1,ht.2.trans_le (hσ w)⟩
  have hu (S : Set ℝ) : (fun r => I r w) =ᶠ[𝓝[rat ∩ S] t] (fun r => P[X | ℱ r] w) := by
    filter_upwards [side_grid ht',mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht.2)] with r hr hr'
    exact hw r hr hr'
  exact hj t ht' d (hd.congr (hu _) (hu _))

end StableHeat.Poisson
