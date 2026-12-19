import checks.GuardedRatio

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

variable (M : GapModel Q N T ρ X X₀ Y Y₀ J K E)

variable (S : Shield Q ℱ T τ X X₀ δ)
include M S

local notation "Xᶜ" => held T τ X
local notation "Yᶜ" => held T τ Y
local notation "Xᵖ" => heldAt T τ X X₀
local notation "Yᵖ" => heldAt T τ Y Y₀
local notation "Uᶜ" => ratioLog Xᶜ Yᶜ
local notation "Uᵖ" => ratioLog Xᵖ Yᵖ

lemma GapModel.held_ratio : ∀ᵐ w ∂Q, ∀ r, Uᶜ r w = ratioLog X Y (min r (τ w)) w := by
  filter_upwards [held_eq S.cut M.gap.trace,held_eq S.cut M.low.trace] with w hx hy r
  simp only [ratioLog,hx,hy]

lemma GapModel.ratio_trace : Trace Q ℱ T Uᶜ Uᵖ := by
  have hx := M.gap.trace.stopped S.cut
  have hy := M.low.trace.stopped S.cut
  refine ⟨⟨|log δ|,?_⟩,fun r hr => ?_,?_,?_,?_⟩
  · filter_upwards [M.clamped_log S,M.held_ratio S] with w hw hh r hr
    rw [hh]
    exact hw _ ⟨le_min hr.1 (S.cut.range w).1,min_le_right ..⟩
  · exact (hx.read _ hr).log.sub (hy.read _ hr).log
  · let _ := pred ℱ
    exact (Measurable.log hx.past).sub (Measurable.log hy.past)
  · filter_upwards [M.ratio_right,M.held_ratio S] with w hr he r ht
    simp only [he]
    rcases le_or_gt (τ w) r with h|h
    · rw [min_eq_right h]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t hu
      rw [min_eq_right (h.trans hu.1)]
    · rw [min_eq_left h.le]
      apply (hr _ ht).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t hu
      rw [min_eq_left (le_of_lt hu)]
  · filter_upwards [M.ratio_left,hit_eq S.cut M.gap.trace,hit_eq S.cut M.low.trace]
      with w hl ha hb r hr
    simp only [held,ratioLog,heldAt,ha,hb]
    by_cases h : τ w < r
    · simp only [ite_eq_left h]
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t ht
      simp only [ite_eq_left (show τ w < t from ht)]
    · simp only [ite_eq_right h]
      apply (hl _ hr).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [ratioLog,ite_eq_right ((le_of_lt ht).trans (not_lt.mp h)).not_gt]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.held_ratio
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.ratio_trace

