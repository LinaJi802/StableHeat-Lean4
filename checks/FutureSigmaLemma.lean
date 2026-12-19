import checks.FutureLimit

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {P : Measure Ω}
  {a s t T : ℝ} {W : Ω → Measure StableHeat.Mark} {A : ∀ n : ℕ, Ω → Lone n}
  {b : ℕ → ℝ}

@[instance_reducible] def future (s : ℝ) (W : Ω → Measure StableHeat.Mark) :=
  MeasurableSpace.comap (later s ∘ W) inferInstance

lemma later_mono (hst : s ≤ t) (ν) : later t (later s ν) = later t ν := by
  rw [later,later,Measure.restrict_restrict (after_meas _),
    inter_eq_self_of_subset_left (show Counting.after t ⊆ Counting.after s from
      fun _ hx => hst.trans_lt hx)]
  rfl

omit m in
lemma future_anti (W : Ω → Measure StableHeat.Mark) : Antitone (fun s => future s W) := by
  intro s t hst
  have hm : Measurable[future s W] (later s ∘ W) := measurable_iff_comap_le.mpr le_rfl
  have he : later t ∘ W = later t ∘ later s ∘ W := funext fun w => (later_mono hst (W w)).symm
  change MeasurableSpace.comap (later t ∘ W) _ ≤ future s W
  rw [he]
  exact ((later_meas t).comp hm).comap_le

lemma later_union (hb : ∀ n, s < b n) (ht : Tendsto b atTop (𝓝 s))
    (B : Set StableHeat.Mark) :
    (⋃ n, B ∩ Counting.after (b n)) = B ∩ Counting.after s := by
  rw [← inter_iUnion]
  congr 1
  ext p
  rw [mem_iUnion]
  exact ⟨fun ⟨n,hn⟩ => (hb n).trans hn,fun h => (ht.eventually (gt_mem_nhds
    (show s < p.1 from h))).exists⟩

omit m in
lemma future_exhaust (W : Ω → Measure StableHeat.Mark) (hb : ∀ n, s < b n)
    (ht : Tendsto b atTop (𝓝 s)) (ha : Antitone b) :
    future s W ≤ ⨆ n, future (b n) W := by
  apply Measurable.comap_le
  let M : MeasurableSpace Ω := ⨆ n, future (b n) W
  have hm (n) : Measurable[M] (later (b n) ∘ W) :=
    measurable_iff_comap_le.mpr (le_iSup (fun n => future (b n) W) n)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have he : (fun w => (later s ∘ W) w B) =
      fun w => ⨆ n, (later (b n) ∘ W) w B := by
    funext w
    simp only [comp_apply,later,Measure.restrict_apply hB]
    rw [← later_union hb ht,Monotone.measure_iUnion]
    exact fun i j hij _ h => ⟨h.1,(ha hij).trans_lt h.2⟩
  rw [he]
  exact Measurable.iSup fun n => (Measure.measurable_coe hB).comp (hm n)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.future_anti
#print axioms Manuscript.Mesh.future_exhaust

