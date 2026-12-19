import checks.TwoTails

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

def spatialTail (r : ℝ) := 𝓝 r ×ˢ comap (fun x : ℝ => |x|) atTop

instance (r) : (spatialTail r).IsCountablyGenerated := by unfold spatialTail; infer_instance

lemma tail_small (h : Tendsto (Function.uncurry U) (spatialTail r) (𝓝 0)) (hc : 0 < c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ t in 𝓝 r, ∀ z, R ≤ |z| → U t z < c := by
  obtain ⟨s,hs,v,hv,hb⟩ := mem_prod_iff.mp (h (gt_mem_nhds hc))
  obtain ⟨w,hw,hv'⟩ := mem_comap.mp hv
  obtain ⟨b,hb'⟩ := mem_atTop_sets.mp hw
  refine ⟨max b 0,le_max_right _ _,?_⟩
  filter_upwards [hs] with t ht z hz
  exact hb (a := (t,z)) ⟨ht,hv' (hb' |z| ((le_max_left b 0).trans hz))⟩

lemma tail_bounded (hu : Continuous (Function.uncurry U))
    (h : Tendsto (Function.uncurry U) (spatialTail r) (𝓝 0)) :
    BddAbove (range (U r)) := by
  obtain ⟨R,_,he⟩ := tail_small h one_pos
  have hc : Continuous (U r) := hu.comp (continuous_const.prodMk continuous_id')
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hc.continuousOn
  refine ⟨max A 1,?_⟩
  rintro _ ⟨z,rfl⟩
  rcases le_total |z| R with hz | hz
  · exact (hA (mem_image_of_mem _ (abs_le.mp hz))).trans (le_max_left _ _)
  · exact (he.self_of_nhds z hz).le.trans (le_max_right _ _)

end StableHeat.Mix

#print axioms StableHeat.Mix.tail_small
#print axioms StableHeat.Mix.tail_bounded

