import checks.AliveSum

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

lemma Mean.same (h : Mean Q ℱ a T X D) (he : ∀ᵐ w ∂Q, ∀ t ∈ Icc (0:ℝ) T, X t w = Y t w) :
    Mean Q ℱ a T Y D := by
  refine ⟨h.int, fun s t hs hst ht W hw => ?_⟩
  rw [← h.law s t hs hst ht W hw]
  apply integral_congr_ae
  filter_upwards [he] with w hh
  simp only [move,hh _ ⟨hs,hst.trans ht⟩,hh _ ⟨hs.trans hst,ht⟩]

include hc hx in
theorem Mean.stopped [IsFiniteMeasure Q] (h : Mean Q ℱ a T X D) :
    Mean Q ℱ a T (held T τ X) (paidUntil τ D) := by
  have hu := hc.active Q
  rw [← active_fee]
  refine ⟨hu.carry le_rfl le_rfl h.int,fun s t hs hst ht W hw => ?_⟩
  obtain ⟨B,hB⟩ := hx.bound
  have hi := linear_cells hx h hu hs hst ht hw
  have h₁ := grid_limit hu hs hst ht hw (h.on_span hs ht)
  have h₂ : Tendsto (gridBill Q a s t W (alive τ) D) atTop
      (𝓝 (value Q s t W (held T τ X))) := by
    refine Tendsto.congr' (.of_forall (fun n => (hi n).2)) ?_
    refine tendsto_integral_of_dominated_convergence (fun w => ‖W w‖ * (B+B))
      (fun n => (hi n).1.aestronglyMeasurable) (hw.int.norm.mul_const (B+B)) ?_
      (alive_limit hc hx hs hst ht W)
    intro n
    filter_upwards [hB] with w hbw
    rw [alive_sum hst,norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    simp only [Real.norm_eq_abs]
    exact add_le_add (hbw _ (Icc_subset_Icc hs ht (upper_mem n hst _)))
      (hbw s ⟨hs,hst.trans ht⟩)
  exact tendsto_nhds_unique h₂ h₁

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.same
#print axioms StableHeat.Growth.Sampling.Quadratic.Mean.stopped

