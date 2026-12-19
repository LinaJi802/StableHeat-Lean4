import checks.SampledWeights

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

def gridBill (Q : Measure Ω) (a s t : ℝ) (W : Ω → ℝ) (L : Track Ω) (D : Fee Ω) (n : ℕ) :=
  bill Q a s t W (fun q => gridWeight L n s t q * D q)

lemma grid_split [SFinite Q] (hl : Trace Q ℱ T L L₀)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) (hi : Integrable D (roll Q a s t)) (n : ℕ) :
    gridBill Q a s t W L D (n+1) =
      gridBill Q a s ((s+t)/2) W L D n + gridBill Q a ((s+t)/2) t W L D n := by
  have h₁ : s ≤ (s+t)/2 := by linarith
  have h₂ : (s+t)/2 ≤ t := by linarith
  have he := roll_add Q a h₁ h₂
  have hu := hw.lift (grid_int hl hs hst ht (n+1) hi)
  rw [he,integrable_add_measure] at hu
  unfold gridBill bill
  rw [he,integral_add_measure hu.1 hu.2]
  congr 1
  · apply integral_congr_ae
    filter_upwards [roll_time Q a s ((s+t)/2)] with q hq
    simp only [gridWeight,cell,ite_eq_left hq.2]
  apply integral_congr_ae
  filter_upwards [roll_time Q a ((s+t)/2) t] with q hq
  simp only [gridWeight,cell,ite_eq_right hq.1.not_ge]

lemma grid_limit (hl : Trace Q ℱ T L L₀) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hw : Weight ℱ Q s W) (hi : Integrable D (roll Q a s t)) :
    Tendsto (gridBill Q a s t W L D) atTop
      (𝓝 (bill Q a s t W (fun q => pastValue L₀ q * D q))) := by
  obtain ⟨B,hB⟩ := hl.bound
  have hb := (hw.lift hi).norm.const_mul B
  refine tendsto_integral_of_dominated_convergence
    (fun q => B * ‖W q.1 * D q‖)
    (fun n => (hw.lift (grid_int hl hs hst ht n hi)).aestronglyMeasurable) hb ?_ ?_
  · intro n
    filter_upwards [roll_time Q a s t,roll_event hB a s t] with q hq hv
    have h₁ : |gridWeight L n s t q| ≤ B := hv _ (Icc_subset_Icc hs ht (cells n hq).1)
    rw [mul_left_comm, norm_mul, Real.norm_eq_abs (gridWeight _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  filter_upwards [roll_time Q a s t,roll_event hl.left a s t] with q hq hv
  exact (((hv _ (Ioc_subset_Ioc hs ht hq)).comp (cell_before hq)).mul_const (D q)).const_mul (W q.1)

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.grid_split
#print axioms StableHeat.Growth.Sampling.Quadratic.grid_limit

