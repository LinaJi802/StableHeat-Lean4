import checks.RatioSides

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

variable [IsProbabilityMeasure P]
include M

lemma GapModel.signed_right (s : ℝ) : ∀ᵐ w ∂Q, ∀ r ∈ Icc (0:ℝ) T,
    Tendsto (fun t => signedLog N s X Y E t w) (𝓝[Icc r T] r) (𝓝 (signedLog N s X Y E r w)) := by
  filter_upwards [M.ratio_right,M.correction_finite s] with w hr hc r ht
  rcases lt_or_ge r s with h | h
  · rw [signedLog_quiet N X Y E h.le]
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t hu
    exact (signedLog_quiet N X Y E (le_of_lt hu) w).symm
  have hu : Tendsto (fun t => ratioLog X Y (min t s) w)
      (𝓝[Icc r T] r) (𝓝 (ratioLog X Y (min r s) w)) := by
    rw [min_eq_right h]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    rw [min_eq_right (h.trans ht'.1)]
  exact (tendsto_const_nhds.mul ((hr r ht).sub hu)).add (hc.right ht.2)

lemma GapModel.signed_left (s : ℝ) : ∀ᵐ w ∂Q, ∀ r ∈ Ioc (0:ℝ) T,
    Tendsto (fun t => signedLog N s X Y E t w) (𝓝[<] r)
      (𝓝 (previousLog N s X X₀ Y Y₀ E r w)) := by
  filter_upwards [M.ratio_left,M.correction_finite s] with w hr hc r ht
  have hu : Tendsto (fun t => ratioLog X Y (min t s) w) (𝓝[<] r)
      (𝓝 (if s < r then ratioLog X Y s w else ratioLog X₀ Y₀ r w)) := by
    split
    · rename_i hs
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hs)] with t ht'
      rw [min_eq_right (le_of_lt ht')]
    · rename_i hs
      apply (hr r ht).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht'
      rw [min_eq_left ((le_of_lt ht').trans (le_of_not_gt hs))]
  exact (tendsto_const_nhds.mul ((hr r ht).sub hu)).add (hc.left ht.2)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signed_right
#print axioms StableHeat.Growth.Sampling.Quadratic.GapModel.signed_left

