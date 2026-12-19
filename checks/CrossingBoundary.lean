import checks.FirstExceedance

noncomputable section
namespace StableHeat.Growth.SourceStop
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b s t r L k : ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
variable {H : Twin N μ η X Y u v} {m₀ : ℝ}
variable {τ : Ω → ℝ}


variable {D : ℝ → Ω → ℝ} {w : Ω}
open Manuscript.Details

omit m in
lemma no_crossing (h : ¬ ∃ t ∈ Icc (0:ℝ) 1, b < D t w) : first D b w = ⊤ := by
  have he : crosses D b w = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨t,_,ht,hh⟩
    exact h ⟨t,ht,hh⟩
  rw [first,he,WithTop.sInf_empty]

omit m in
lemma boundary (hr : IsRightContinuous (fun t => D (max t 0) w))
    (he : first D b w ≤ ↑(1:ℝ)) : b ≤ D (clipped D b w) w := by
  have hs := clipped_mem D b w
  have hh := (clipped_val D b w).trans (min_eq_left he)
  by_contra! hn
  have hl : D (max (clipped D b w) 0) w < b := by rwa [max_eq_left hs.1]
  obtain ⟨z,hz,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hr _).tendsto.eventually (gt_mem_nhds hl))
  have ht : first D b w < ↑z := hh.symm.trans_lt (WithTop.coe_lt_coe.mpr hz)
  obtain ⟨t,ht,htz,hb⟩ := first_lt.mp ht
  have he' := WithTop.coe_le_coe.mp (hh.trans_le (first_le ht hb))
  rcases he'.eq_or_lt with e|e
  · exact hb.not_ge (e ▸ hn.le)
  have hi : D (max t 0) w < b := h ⟨e,htz⟩
  rw [max_eq_left ht.1] at hi
  exact hi.not_ge hb.le

omit m in
lemma detect (hr : IsRightContinuous (fun t => D (max t 0) w)) :
    first D b w < ↑r ↔ ∃ q : ℚ, (q : ℝ) ∈ Icc 0 1 ∧ (q:ℝ) < r ∧ b < D q w := by
  rw [first_lt]
  constructor
  · rintro ⟨t,ht,ht',hh⟩
    rcases ht.2.eq_or_lt with h|h
    · subst t
      exact ⟨1,by simp,by simpa using ht',by simpa using hh⟩
    have hl : b < D (max t 0) w := by rwa [max_eq_left ht.1]
    obtain ⟨z,hz,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((hr _).tendsto.eventually (lt_mem_nhds hl))
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min (show t < z from hz) (lt_min h ht'))
    obtain ⟨h₁,h₂,h₃⟩ := (show (q:ℝ) < z ∧ (q:ℝ) < 1 ∧ (q:ℝ) < r from by
      simpa only [lt_min_iff] using hq')
    have hc := ht.1.trans hq.le
    refine ⟨q,⟨hc,h₂.le⟩,h₃,?_⟩
    have hhi : b < D (max (q:ℝ) 0) w := hu ⟨hq,h₁⟩
    rwa [max_eq_left hc] at hhi
  rintro ⟨q,hq,hq',hi⟩
  exact ⟨q,hq,hq',hi⟩

end StableHeat.Growth.SourceStop

#print axioms StableHeat.Growth.SourceStop.no_crossing
#print axioms StableHeat.Growth.SourceStop.boundary
#print axioms StableHeat.Growth.SourceStop.detect

