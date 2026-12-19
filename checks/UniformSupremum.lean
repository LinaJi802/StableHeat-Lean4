import checks.UniformTailLemma

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {U V : SpaceTime} {ι : Type*} {L' : Filter ι} {X Y τ : ι → ℝ}

theorem continuous_supremum (hu : Continuous (Function.uncurry U))
    (hn : ∀ t z, 0 ≤ U t z)
    (h : ∀ r, Tendsto (Function.uncurry U) (spatialTail r) (𝓝 0)) :
    Continuous fun r => ⨆ z, U r z := by
  have hb (r) := tail_bounded hu (h r)
  apply continuous_iff_continuousAt.mpr
  intro r
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hc
    obtain ⟨z,hz⟩ := exists_lt_of_lt_ciSup hc
    have hh : Continuous (fun t => U t z) := hu.comp (continuous_id'.prodMk continuous_const)
    filter_upwards [(hh.tendsto r).eventually (lt_mem_nhds hz)] with t ht
    exact lt_of_lt_of_le ht (le_ciSup (hb t) z)
  · intro b hc
    obtain ⟨c,hc',hd⟩ := exists_between hc
    have h₀ := (hn r 0).trans (le_ciSup (hb r) 0)
    obtain ⟨R,hR,hs⟩ := tail_small (h r) (h₀.trans_lt hc')
    have hh := (isCompact_Icc (a := -R) (b := R)).continuous_sSup (f := U) hu
    have hr : sSup (U r '' Icc (-R) R) < c := by
      refine lt_of_le_of_lt (csSup_le ?_ ?_) hc'
      · exact (nonempty_Icc.mpr (neg_le_self hR)).image _
      · rintro _ ⟨z,_,rfl⟩
        exact le_ciSup (hb r) z
    filter_upwards [(hh.tendsto r).eventually (gt_mem_nhds hr),hs] with t ht ht'
    refine lt_of_le_of_lt (ciSup_le fun z => ?_) hd
    rcases le_total |z| R with hz | hz
    · exact le_trans (le_csSup ((hb t).mono (image_subset_range _ _))
        (mem_image_of_mem (U t) (abs_le.mp hz))) (le_of_lt ht)
    · exact (ht' z hz).le

end StableHeat.Mix

#print axioms StableHeat.Mix.continuous_supremum

