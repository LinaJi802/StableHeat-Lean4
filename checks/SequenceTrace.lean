import checks.GridSequence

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

variable {E : Fee Ω} {δ : ℝ} {w₀ : Ω} {p : Mark} {σ τ : Ω → ℝ}


variable {V V₀ : ℕ → Track Ω} {ζ : ℕ → Ω → ℝ} {fees : ℕ → Fee Ω}

lemma along_trace (h : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, agrees T (V n) X w)
    (hv : ∀ n, Trace Q ℱ T (V n) (V₀ n)) (hb : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, |X r w| ≤ B) :
    Trace Q ℱ T (along V) (along V₀) := by
  have he := along_eq h
  refine ⟨⟨B,?_⟩,fun r hr => ?_,?_,?_,?_⟩
  · filter_upwards [he,hb] with w hw hh r hr
    rw [hw r hr]
    exact hh r hr
  · exact Measurable.liminf (fun n => (hv n).read _ hr)
  · let _ := pred ℱ
    exact Measurable.liminf (fun n => (hv n).past)
  · filter_upwards [he,h,ae_all_iff.mpr fun n => (hv n).right] with w he' hw hr t ht
    obtain ⟨n,hn⟩ := hw.exists
    rw [he' _ ht,← hn _ ht]
    apply (hr n t ht).congr'
    filter_upwards [self_mem_nhdsWithin] with r hs
    have hu : r ∈ Icc (0:ℝ) T := ⟨ht.1.trans hs.1,hs.2⟩
    exact (hn r hu).trans (he' r hu).symm
  · filter_upwards [he,h,along_left h hv,ae_all_iff.mpr fun n => (hv n).left]
      with w he' hw hl hr t ht
    obtain ⟨n,hn,hn'⟩ := (hw.and hl).exists
    rw [← hn' _ ht]
    apply (hr n t ht).congr'
    filter_upwards [(past_filter ht) self_mem_nhdsWithin] with r hu
    exact (hn r hu).trans (he' r hu).symm

lemma agree_before (hx : Trace Q ℱ T X X₀) (hy : Trace Q ℱ T Y Y₀) (hc : Cutoff ℱ T τ)
    (he : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T, X r w = Y (min r (τ w)) w) :
    ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T, r ≤ τ w → X₀ r w = Y₀ r w := by
  filter_upwards [he,hx.left,hy.left] with w hw ha hb r hr ht
  have hg : agrees (τ w) X Y w := fun t hu =>
    (hw t ⟨hu.1,hu.2.trans (hc.range w).2⟩).trans (by rw [min_eq_left hu.2])
  exact hg.prior (ha r hr) (hb r hr) ⟨hr.1,ht⟩

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.along_trace
#print axioms StableHeat.Growth.Sampling.Quadratic.agree_before

