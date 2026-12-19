import checks.ConditionalRain

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
open Counting
variable {Q : Measure Record} {A : Set Record} {f : Mark → ℝ}

@[instance_reducible] def going (s : ℝ) := MeasurableSpace.comap (later s ∘ marks) inferInstance

lemma mgoing (s : ℝ) : Measurable[going s] (later s ∘ marks) := fun D hd => ⟨D,hd,rfl⟩

lemma going_anti : Antitone going := by
  intro s t h
  have hm := (later_meas t).comp (mgoing s)
  have he : later t ∘ (later s ∘ marks) = later t ∘ marks := by
    funext R
    exact Measure.restrict_restrict_of_subset (show after t ⊆ after s from
      fun p hp => h.trans_lt hp)
  rw [he] at hm
  exact hm.comap_le

abbrev Above (s : ℝ) := {q : ℚ // s < (q:ℝ)}

lemma smaller (i j : Above s) : ∃ k : Above s, (k.val:ℝ) ≤ i.val ∧ (k.val:ℝ) ≤ j.val := by
  rcases le_total (i.val:ℝ) j.val with h|h
  · exact ⟨i,le_rfl,h⟩
  exact ⟨j,h,le_rfl⟩

lemma going_directed (s) : Directed (· ≤ ·) (fun q : Above s => going q.val) := by
  intro i j
  obtain ⟨k,hi,hj⟩ := smaller i j
  exact ⟨k,going_anti hi,going_anti hj⟩

lemma going_exact (s) :
    going s = ⨆ q : Above s, going q.val := by
  refine le_antisymm ?_ (iSup_le fun q => going_anti q.2.le)
  let K := ⨆ q : Above s, going q.val
  suffices hm : Measurable[K] (later s ∘ marks) from hm.comap_le
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  let V : Above s → Set Mark := fun q => B ∩ after q.val
  have hh : Directed (· ⊆ ·) V := by
    intro i j
    obtain ⟨k,hi,hj⟩ := smaller i j
    exact ⟨k,fun _ h => ⟨h.1,hi.trans_lt h.2⟩,fun _ h => ⟨h.1,hj.trans_lt h.2⟩⟩
  have he : B ∩ after s = ⋃ q, V q := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,hu⟩ := exists_rat_btwn (show s < p.1 from h.2)
      exact mem_iUnion.mpr ⟨⟨q,hq⟩,h.1,hu⟩
    intro h
    obtain ⟨q,h₁,h₂⟩ := mem_iUnion.mp h
    exact ⟨h₁,q.2.trans h₂⟩
  have eq : (fun R => (later s ∘ marks) R B) =
      fun R => ⨆ q : Above s, (later q.val ∘ marks) R B := by
    funext R
    simp only [comp_apply,later,Measure.restrict_apply hB,he]
    exact hh.measure_iUnion
  rw [eq]
  let _ := K
  refine Measurable.iSup fun q => ?_
  exact ((Measure.measurable_coe hB).comp (mgoing q.val)).mono (le_iSup (fun q : Above s =>
    going q.val) q) le_rfl

end StableHeat.Restart

#print axioms StableHeat.Restart.going_anti
#print axioms StableHeat.Restart.going_exact

