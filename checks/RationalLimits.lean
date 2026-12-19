import checks.OneSidedControl

noncomputable section
namespace StableHeat.Restart.Skeleton
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Metric
variable {E : Type} [MetricSpace E] {F : ℚ → E} {X : ℝ → E} {t ε : ℝ}

def right (t : ℝ) := comap (fun q : ℚ => (q:ℝ)) (𝓝[>] t)
def left (t : ℝ) := comap (fun q : ℚ => (q:ℝ)) (𝓝[<] t)

instance (t : ℝ) : (right t).NeBot := by
  refine comap_neBot_iff.mpr fun S hS => ?_
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  obtain ⟨q,hq⟩ := exists_rat_btwn (show t < b from hb)
  exact ⟨q,h hq⟩

instance (t : ℝ) : (left t).NeBot := by
  refine comap_neBot_iff.mpr fun S hS => ?_
  obtain ⟨b,hb,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hS
  obtain ⟨q,hq⟩ := exists_rat_btwn (show b < t from hb)
  exact ⟨q,h hq⟩

instance (t : ℝ) : (right t).IsCountablyGenerated := by unfold right; infer_instance

lemma right_cauchy (hf : regular F) (t : ℝ) : Cauchy (map F (right t)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨B,hb,hB⟩ := around hf (show 0 < ε/3 by positivity) t
  obtain ⟨b,hu,h⟩ := before hb hB he
  have hw : {q : ℚ | (q:ℝ) ∈ Ioo t b} ∈ right t :=
    tendsto_comap (Ioo_mem_nhdsGT hu)
  refine ⟨_,image_mem_map hw,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact h x y hx hy

lemma left_cauchy (hf : regular F) (t : ℝ) : Cauchy (map F (left t)) := by
  refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε he => ?_⟩
  obtain ⟨B,hb,hB⟩ := around hf (show 0 < ε/3 by positivity) t
  obtain ⟨b,hu,h⟩ := after hb hB he
  have hw : {q : ℚ | (q:ℝ) ∈ Ioo b t} ∈ left t :=
    tendsto_comap (Ioo_mem_nhdsLT hu)
  refine ⟨_,image_mem_map hw,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact h x y hx hy

variable [CompleteSpace E] [Nonempty E]

theorem right_limit (hf : regular F) (t : ℝ) :
    Tendsto F (right t) (𝓝 ((right t).limUnder F)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (right_cauchy hf t))

theorem left_limit (hf : regular F) (t : ℝ) :
    Tendsto F (left t) (𝓝 ((left t).limUnder F)) :=
  tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp (left_cauchy hf t))

end StableHeat.Restart.Skeleton

#print axioms StableHeat.Restart.Skeleton.right_limit
#print axioms StableHeat.Restart.Skeleton.left_limit

