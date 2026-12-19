import StableHeat.Spectral

/-! Heat equations on a closed time interval, tested against all backward heat kernels. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Shooting
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D : ℝ} {u v F G V W : SpaceTime} {f g : ℝ → ℝ}


structure Segment (s T : ℝ) (u F : SpaceTime) : Prop where
  bb : ∀ t ∈ Icc s T, BB (u t)
  bound : ∃ C ≥ 0, ∀ t ∈ Icc s T, ∀ x, |u t x| ≤ C
  source : ∀ t ∈ Icc s T, BB (F t)
  ac : ∀ {b t}, s ≤ b → b ≤ t → t ≤ T → ∀ x,
    AbsolutelyContinuousOnInterval (back u t x) b t
  diff : ∀ {b t}, s ≤ b → b ≤ t → t ≤ T → ∀ x,
    ∀ᵐ r ∂volume.restrict (Ioo b t), HasDerivAt (back u t x) (back F t x r) r

lemma segment (h : Trajectory u F) (hs : 0 < s) (ht : s ≤ T) :
    Segment s T u F :=
  ⟨fun _ hr => h.bb _ (hs.trans_le hr.1),h.bound _ _ hs ht,
    fun _ hr => h.source _ (hs.trans_le hr.1),
    fun h₁ h₂ _ => h.ac (hs.trans_le h₁) h₂,fun h₁ h₂ _ => h.diff (hs.trans_le h₁) h₂⟩

namespace Segment

lemma restrict (h : Segment s T u F) (hs : s ≤ b) (ht : t ≤ T) : Segment b t u F := by
  obtain ⟨C,hC,hb⟩ := h.bound
  have he := Icc_subset_Icc hs ht
  exact ⟨fun _ hr => h.bb _ (he hr),⟨C,hC,fun _ hr => hb _ (he hr)⟩,fun _ hr =>
    h.source _ (he hr),fun h₁ h₂ h₃ => h.ac (hs.trans h₁) h₂ (h₃.trans ht),
    fun h₁ h₂ h₃ => h.diff (hs.trans h₁) h₂ (h₃.trans ht)⟩

lemma congr (h : Segment s T u F) (he : ∀ r ∈ Icc s T, ∀ x, F r x = G r x) :
    Segment s T u G := by
  refine ⟨h.bb,h.bound,fun r hr => ?_,h.ac,?_⟩
  · rw [← funext (he r hr)]; exact h.source _ hr
  · intro b t hb hbt ht x
    filter_upwards [h.diff hb hbt ht x,ae_restrict_mem measurableSet_Ioo] with r hh hr
    rw [back,← funext (he r ⟨hb.trans hr.1.le,hr.2.le.trans ht⟩)]
    exact hh

lemma sub (h : Segment s T u F) (k : Segment s T v G) :
    Segment s T (fun r y => u r y-v r y) (fun r y => F r y-G r y) := by
  refine ⟨fun _ hr => (h.bb _ hr).sub (k.bb _ hr),?_,fun _ hr =>
    (h.source _ hr).sub (k.source _ hr),?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := h.bound
    obtain ⟨D,hD,hd⟩ := k.bound
    exact ⟨C+D,add_nonneg hC hD,fun r hr y =>
      (abs_sub _ _).trans (add_le_add (hc _ hr _) (hd _ hr _))⟩
  · intro b t hb hbt ht x
    apply ((h.ac hb hbt ht x).sub (k.ac hb hbt ht x)).congr
    rw [uIcc_of_le hbt]
    exact fun _ hr => (P_sub (h.bb _ (Icc_subset_Icc hb ht hr)) (k.bb _ (Icc_subset_Icc hb ht hr)) _ _).symm
  · intro b t hb hbt ht x
    filter_upwards [ae_restrict_mem measurableSet_Ioo,h.diff hb hbt ht x,k.diff hb hbt ht x]
      with r hr h₁ h₂
    have hp := Icc_subset_Icc hb ht (Ioo_subset_Icc_self hr)
    apply ((h₁.sub h₂).congr_of_eventuallyEq ?_).congr_deriv
    · exact (P_sub (h.source _ hp) (k.source _ hp) _ _).symm
    · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with z hz
      have h' := Icc_subset_Icc hb ht (Ioo_subset_Icc_self hz)
      exact P_sub (h.bb _ h') (k.bb _ h') _ _

end Segment
end StableHeat.Mix

