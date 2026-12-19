import checks.RawState

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

section
variable {E : Type*} [TopologicalSpace E] {F : ℝ → E}

lemma clip_cadlag (hc : IsCadlag F) : IsCadlag (fun t => F (max t 0)) := by
  constructor
  · intro t
    change Tendsto _ (𝓝[>] t) (𝓝 (F (max t 0)))
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
      refine (show Tendsto F (𝓝[>] t) (𝓝 (F t)) from hc.isRightContinuous t).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [max_eq_left (ht.trans (le_of_lt hr))]
    rw [max_eq_right (le_of_not_ge ht)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp ht))] with r hr
    rw [max_eq_right (le_of_lt hr)]
  · intro t
    by_cases ht : 0 < t
    · refine ⟨_,(hc.tendsto_nhdsLT_leftLim t).congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with r hr
      rw [max_eq_left hr]
    refine ⟨F 0,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [max_eq_right ((le_of_lt hr).trans (not_lt.mp ht))]

open TopologicalSpace

theorem countable_jumps [SecondCountableTopology E] [T2Space E] (hc : IsCadlag F) :
    {t | F t ≠ leftLim F t}.Countable := by
  obtain ⟨b,hb,_,hh⟩ := exists_countable_basis E
  let isolated (U : Set E) := {t ∈ F ⁻¹' U | 𝓝[(F ⁻¹' U) ∩ Iio t] t = ⊥}
  have hu : (⋃ U ∈ b, isolated U).Countable :=
    hb.biUnion fun _ _ => countable_setOfPred_isolated_left_within
  refine hu.mono fun t ht => ?_
  obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation (show F t ≠ leftLim F t from ht)
  obtain ⟨W,hw,ht,hW⟩ := hh.exists_subset_of_mem_open hu hU
  refine mem_iUnion₂.mpr ⟨W,hw,ht,empty_mem_iff_bot.mp ?_⟩
  have hl := (hc.tendsto_nhdsLT_leftLim t).mono_left
    (nhdsWithin_mono t (inter_subset_right (s := F ⁻¹' W)))
  filter_upwards [hl (hV.mem_nhds hv),self_mem_nhdsWithin] with r hr he
  exact (disjoint_left.mp hd (hW he.1) hr).elim

theorem left_ae [SecondCountableTopology E] [T2Space E] (hc : IsCadlag F) :
    ∀ᵐ t ∂volume, Tendsto F (𝓝[<] t) (𝓝 (F t)) := by
  have he : ∀ᵐ t ∂volume, F t = leftLim F t :=
    ae_iff.mpr ((countable_jumps hc).measure_zero _)
  filter_upwards [he] with t ht
  rw [ht]
  exact hc.tendsto_nhdsLT_leftLim t

end

end StableHeat.Restart

#print axioms StableHeat.Restart.clip_cadlag
#print axioms StableHeat.Restart.countable_jumps
#print axioms StableHeat.Restart.left_ae

