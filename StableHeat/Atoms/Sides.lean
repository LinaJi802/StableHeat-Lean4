import StableHeat.Atoms.Marks

/-! The two one-sided limits of a cumulative integral. Only the
counting measure has atoms on time slices. -/
noncomputable section
namespace StableHeat.Poisson
open Set Real MeasureTheory Function Filter Topology
open scoped ENNReal NNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t r c v T L : ℝ} {N : Noise a P ℱ}
  {F G : Field Ω} {X Y Z V W : Ω → ℝ} {b : Prop} {A : Set Ω}
variable {D : Set ℝ} {p : Mark} {ν : Measure Mark} {f : Mark → ℝ}

def beforeStrict (t : ℝ) (f : Mark → ℝ) (p : Mark) := if p.1 < t then f p else 0

lemma before_integrable (hi : Integrable f ν) (t : ℝ) :
    Integrable (Slab.before t f) ν :=
  hi.indicator (measurableSet_le measurable_fst (measurable_const (a := t)))

lemma beforeStrict_integrable (hi : Integrable f ν) (t : ℝ) :
    Integrable (beforeStrict t f) ν :=
  hi.indicator (measurableSet_lt measurable_fst (measurable_const (a := t)))

lemma before_limit {l : Filter ℝ} [l.IsCountablyGenerated] {g : Mark → ℝ}
    (hi : Integrable f ν)
    (hl : ∀ p, Tendsto (fun s => Slab.before s f p) l (𝓝 (g p))) :
    Tendsto (fun s => ∫ p, Slab.before s f p ∂ν) l (𝓝 (∫ p, g p ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall (fun s => (before_integrable hi s).aestronglyMeasurable)) ?_ hi.abs
    (ae_of_all _ hl)
  exact .of_forall fun s => ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]
    unfold Slab.before
    split <;> simp

lemma before_right (hi : Integrable f ν) (t : ℝ) :
    Tendsto (fun s => ∫ p, Slab.before s f p ∂ν) (𝓝[>] t)
      (𝓝 (∫ p, Slab.before t f p ∂ν)) := by
  refine before_limit hi (fun p => tendsto_const_nhds.congr' ?_)
  by_cases hp : p.1 ≤ t
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Slab.before,ite_eq_left hp,ite_eq_left (hp.trans (le_of_lt hs))]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hp))] with s hs
  simp only [Slab.before,ite_eq_right hp,ite_eq_right (not_le.mpr hs)]

lemma before_left (hi : Integrable f ν) (t : ℝ) :
    Tendsto (fun s => ∫ p, Slab.before s f p ∂ν) (𝓝[<] t)
      (𝓝 (∫ p, beforeStrict t f p ∂ν)) := by
  refine before_limit hi (fun p => tendsto_const_nhds.congr' ?_)
  by_cases hp : p.1 < t
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)] with s hs
    simp only [Slab.before,beforeStrict,ite_eq_left hp,ite_eq_left (le_of_lt hs)]
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Slab.before,beforeStrict,ite_eq_right hp,
    ite_eq_right (not_le.mpr (lt_of_lt_of_le hs (not_lt.mp hp)))]

lemma before_diff (hi : Integrable f ν) (t : ℝ) :
    (∫ p, Slab.before t f p ∂ν) - (∫ p, beforeStrict t f p ∂ν) =
      ∫ p in Cloud.level t, f p ∂ν := by
  rw [← integral_sub (before_integrable hi t) (beforeStrict_integrable hi t),
    ← integral_indicator (Cloud.mlevel t)]
  refine integral_congr_ae (ae_of_all _ (fun p => ?_))
  rcases lt_trichotomy p.1 t with h|h|h
  · simp [Slab.before,beforeStrict,h,h.le,Cloud.level,h.ne]
  · simp [Slab.before,beforeStrict,h,Cloud.level]
  · simp [Slab.before,beforeStrict,not_le.mpr h,not_lt.mpr h.le,Cloud.level,h.ne']

lemma SimpleMarks.level_eq (h : SimpleMarks ν) (hp : ν {p} ≠ 0) :
    ν.restrict (Cloud.level p.1) = Measure.dirac p := by
  obtain ⟨_,h₁,h₂⟩ := h.atom hp
  have he : ν (Cloud.level p.1 \ {p}) = 0 := by
    rw [measure_sdiff (singleton_subset_iff.mpr rfl) (measurableSet_singleton p).nullMeasurableSet
      (h₁.trans_ne ENNReal.one_ne_top),h₁,h₂,tsub_self]
  have hs : Cloud.level p.1 =ᵐ[ν] ({p} : Set Mark) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp he] with q hq
    exact ⟨fun e => Classical.byContradiction fun h' => hq ⟨e,h'⟩,
      fun e => (show ({p} : Set Mark) ⊆ Cloud.level p.1 from singleton_subset_iff.mpr rfl) e⟩
  rw [Measure.restrict_congr_set hs,Measure.restrict_singleton,h₁,one_smul]

end StableHeat.Poisson
