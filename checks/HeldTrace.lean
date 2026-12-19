import checks.PastHit

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}
variable {X Y L : Track Ω} {F F' : Edges Ω} {D J J' : Fee Ω} {c d : ℝ}
variable {X₀ Y₀ L₀ : Track Ω} {I K : Fee Ω}

variable {σ τ : Ω → ℝ}
open Joint

variable (hc : Cutoff ℱ T τ) (hx : Trace Q ℱ T X X₀)

lemma Changes.heldAt (hj : Changes Q N T X X₀ J) (hc : Cutoff ℱ T τ) :
    Changes Q N T (held T τ X) (Quadratic.heldAt T τ X X₀) (paidUntil τ J) := by
  refine ⟨hc.mark hj.mark,?_⟩
  filter_upwards [hj.jumps] with w hw p hp hn
  rcases lt_or_ge (τ w) p.1 with h|h
  · simp [held,Quadratic.heldAt,paidUntil,h,h.not_ge]
  · simpa only [held,Quadratic.heldAt,paidUntil,ite_eq_right h.not_gt,ite_eq_left h] using
      hw p hp hn

include hc hx in
lemma Trace.stopped : Trace Q ℱ T (held T τ X) (heldAt T τ X X₀) := by
  refine ⟨?_,fun _ => held_read hc hx,held_past hc hx,?_,?_⟩
  · obtain ⟨b,hb⟩ := hx.bound
    refine ⟨b,?_⟩
    filter_upwards [held_eq hc hx,hb] with w hw hb' t ht
    rw [hw]
    exact hb' _ ⟨le_min ht.1 (hc.range w).1,(min_le_left _ _).trans ht.2⟩
  · filter_upwards [held_eq hc hx,hx.right] with w he hw s hs
    simp only [he]
    rcases le_or_gt (τ w) s with h|h
    · rw [min_eq_right h]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [min_eq_right (h.trans ht.1)]
    · rw [min_eq_left h.le]
      apply (hw _ hs).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t ht
      rw [min_eq_left (le_of_lt ht)]
  · filter_upwards [hit_eq hc hx,hx.left] with w he hw s hs
    simp only [held,heldAt,he]
    split
    next h =>
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht
      rw [ite_eq_left (show τ w < t from ht)]
    next h =>
      apply (hw _ hs).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ite_eq_right ((le_of_lt ht).trans (not_lt.mp h)).not_gt]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Trace.stopped
#print axioms StableHeat.Growth.Sampling.Quadratic.Changes.heldAt

