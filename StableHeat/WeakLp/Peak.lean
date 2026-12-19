import StableHeat.WeakLp.Hit
import StableHeat.Integrals.Version

/-! The supremum is over all real times up to T, including T.
A countable grid suffices by right continuity. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {I : ℝ → Ω → ℝ}

def clockGrid (T : ℝ) := insert T (Joint.rat ∩ Icc 0 T)

lemma grid_count (T) : (clockGrid T).Countable :=
  (show (Joint.rat ∩ Icc 0 T).Countable from (countable_range _).mono inter_subset_left).insert _

lemma grid_times (hT : 0 ≤ T) : clockGrid T ⊆ Icc 0 T := by
  rintro r (rfl|hr)
  · exact ⟨hT,le_rfl⟩
  · exact hr.2

def peak (I : ℝ → Ω → ℝ) (T : ℝ) (w : Ω) :=
  sSup ((fun r => |I r w|) '' Icc 0 T)

omit m in
lemma peak_nonneg (I : ℝ → Ω → ℝ) (T) (w) : 0 ≤ peak I T w :=
  Real.sSup_nonneg (by rintro _ ⟨_,_,rfl⟩; exact abs_nonneg _)

omit m in
lemma peak_hit {w} (hc : IsCadlag (fun t => I (max t 0) w)) (hT : 0 ≤ T) (v) :
    v < peak I T w ↔ w ∈ crossing (clockGrid T) I v := by
  have hb : BddAbove ((fun t => |I t w|) '' Icc 0 T) := by
    obtain ⟨C,hC⟩ := (isBounded_image_of_isCadlag_of_isCompact hc
      (isCompact_Icc (a := 0) (b := T))).exists_norm_le
    refine ⟨C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    simpa only [max_eq_left ht.1,Real.norm_eq_abs] using hC _ ⟨t,ht,rfl⟩
  rw [peak,lt_csSup_iff hb ((nonempty_Icc.mpr hT).image _)]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,hv⟩
    rcases ht.2.eq_or_lt with rfl|hl
    · exact ⟨t,mem_insert _ _,ht.1,hv,mem_univ _⟩
    obtain ⟨q,hq,_,he⟩ := Paper.short_sequence t
    have hm : Tendsto q atTop (𝓝[>] t) :=
      he.mono_right (nhdsWithin_mono _ inter_subset_right)
    have hx := ((hc.isRightContinuous t).tendsto.comp hm).abs
    rw [max_eq_left ht.1] at hx
    obtain ⟨n,hn,hn',hn''⟩ := ((he.eventually self_mem_nhdsWithin).and
      (((hm.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hl)).and
        (hx.eventually (lt_mem_nhds hv)))).exists
    have h₀ := ht.1.trans (hq n)
    refine ⟨q n,Or.inr ⟨hn.1,h₀,le_of_lt hn'⟩,h₀,?_,mem_univ _⟩
    simpa only [comp_apply,max_eq_left h₀] using! hn''
  · rintro ⟨t,ht,_,hv,_⟩
    exact ⟨_,⟨t,grid_times hT ht,rfl⟩,hv⟩

omit [IsProbabilityMeasure P] in
lemma peak_event (hc : ∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w)) (hT : 0 ≤ T) (v) :
    {w | v < peak I T w} =ᵐ[P] crossing (clockGrid T) I v :=
  hc.mono fun _ hw => peak_hit hw hT v

omit [IsProbabilityMeasure P] in
lemma peak_meas [ℱ.IsComplete P] (hc : ∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w))
    (hT : 0 ≤ T) (hm : ∀ s ∈ Icc 0 T, Measurable[ℱ s] (I s)) :
    Measurable[ℱ T] (peak I T) := by
  apply measurable_of_Ioi
  intro v
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) ?_ (peak_event hc hT v)
  apply @Cross.mhit Ω (ℱ T) _ _ _ (grid_count T) _ (fun _ => MeasurableSet.univ)
  intro t ht
  have hr := grid_times hT ht
  exact ℱ.mono hr.2 _ (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (hm t hr)))

end StableHeat.Poisson
