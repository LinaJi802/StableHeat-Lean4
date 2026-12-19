import checks.LeftExpansion

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Cloud Function
variable {a d s t : ℝ} {μ : State} {ω : World} {p : Mark}

lemma tendsto_source_left (a d μ ω) (ht : 0 < t) (p : Mark) :
    Tendsto (fun s => source a d μ ω p (max s 0)) (𝓝[<] t) (𝓝 (leftSource a d μ ω p t)) := by
  by_cases hp : p.1 < t
  · have hb := (beam_cont a d (atom p.2.1) (size_nn a d μ ω p)).comp
      (show Continuous (fun s => s-p.1) by fun_prop)
    have hl := (hb.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))
    simp only [Function.comp_apply,max_eq_left (sub_nonneg.mpr hp.le)] at hl
    rw [leftSource,ite_eq_left hp,source,ite_eq_left hp.le]
    refine hl.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with s hs hs'
    have h : p.1 < s := hs'
    rw [Function.comp_apply,source,max_eq_left (le_of_lt hs),ite_eq_left h.le,max_eq_left (sub_nonneg.mpr h.le)]
  rw [leftSource,ite_eq_right hp]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hle := (show s < t from hs).trans_le (le_of_not_gt hp)
  exact (ite_eq_right (not_le.mpr (max_lt hle (ht.trans_le (le_of_not_gt hp))))).symm

/-- Erasing the current time slice gives exactly the weak left limit,
simultaneously at every positive time on the same sample. -/
lemma Good.wipe_left (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (ht : 0 < t) :
    state a d μ t (wipe t ω) = leftLim (fun r => state a d μ (max r 0) ω) t := by
  refine tendsto_nhds_unique ?_ ((h.cadlag ha hd).tendsto_nhdsLT_leftLim t)
  rw [h.left_expansion ha hd]
  have hb := ((beam_cont a d μ zero_le_one).tendsto t).mono_left
    (nhdsWithin_le_nhds (s := Iio t))
  rw [max_eq_left ht.le] at hb
  have hs : Tendsto (fun r => ∑ p ∈ h.points t, source a d μ ω p (max r 0))
      (𝓝[<] t) (𝓝 (∑ p ∈ h.points t, leftSource a d μ ω p t)) :=
    tendsto_finsetSum _ fun p _ => tendsto_source_left a d μ ω ht p
  refine (hb.add hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (h.expansion ha hd (max_le (show r < t from hr).le ht.le)).symm

end StableHeat.Cut

#print axioms StableHeat.Cut.tendsto_source_left
#print axioms StableHeat.Cut.Good.wipe_left

