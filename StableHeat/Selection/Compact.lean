import StableHeat.Selection.Tight
import StableHeat.Selection.Lower

/-! Compact containment in the entire time box, uniformly for all cutoffs. -/
noncomputable section
namespace StableHeat.Selection
open Set Real MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Mix (grid grid_pos grid_le grid_lim grid_anti pulse pulse_pos Bounds Pass ledger)
open scoped ENNReal NNReal
variable {a b c d s t r h ε x y z η L C B β k D R : ℝ} {μ ν : State} {j i : ℕ}
  {ω : World} {p q : Mark} {H : Bounds} {u : ℕ → State} {e : ℕ → ℝ}


lemma kernel_two (ht : t ∈ Icc (1:ℝ) 2) (x) : K t x ≤ 2 * K 2 x := by
  have ht' := zero_lt_one.trans_le ht.1
  have hs : 1 ≤ √t := by simpa using sqrt_le_sqrt ht.1
  have hs' : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
  have hz := Form.Z_pos
  unfold K
  rw [← mul_assoc]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hs' hz.le,mul_le_mul_of_nonneg_left hs hz.le]
  · rw [exp_le_exp,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht.2 (sq_nonneg x)]

lemma diffuse_two (ht : t ∈ Icc (1:ℝ) 2) (μ) :
    Cut.diffuse t μ ≤ (2:ℝ≥0) • Cut.diffuse 2 μ := by
  have ht' := zero_lt_one.trans_le ht.1
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Cut.diffuse,ite_eq_left ht',smul_apply,Cut.diffuse,ite_eq_left (by norm_num : (0:ℝ) < 2),
    withDensity_apply _ hA,withDensity_apply _ hA]
  change _ ≤ ((2:ℝ≥0):ℝ≥0∞) * ∫⁻ x in A, Cut.heat μ 2 x
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun x => ?_
  rw [Cut.heat,Cut.heat,show ((2:ℝ≥0):ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  rw [M,M,← eval_scale]
  exact integral_mono (heatTest_data ht' x).toBB.integrable
    ((heatTest_data (by norm_num : (0:ℝ)<2) x).toBB.integrable.const_mul 2)
    fun y => kernel_two ht (y-x)

lemma compact_states (ha : a ∈ Ioo (1:ℝ) 2) (μ) (he : 0 < ε) :
    ∃ K : Set State, IsCompact K ∧ MeasurableSet K ∧ ∀ d > 0, ∀ t ∈ Icc (1:ℝ) 2,
      (base a).real (Cut.state a d μ t ⁻¹' K)ᶜ ≤ ε := by
  let I := Ioi (0:ℝ) × Icc (1:ℝ) 2
  let X := fun i : I => Cut.state a i.1 μ i.2
  have hm i : Measurable (X i) := Cut.mstate _ _ _ measurable_const measurable_id'
  let ρ := (2:ℝ≥0) • Cut.diffuse 2 μ
  have hi (i : I) A (hA : MeasurableSet A) : (∫⁻ ω, (X i ω : Measure ℝ) A ∂base a) ≤ ρ A :=
    (Joint.mass_lintegral ha i.1.2 μ (zero_le_one.trans i.2.2.1) hA).trans_le
      (diffuse_two i.2.2 μ A)
  obtain ⟨K,hK,hm',hh⟩ := Loeb.tight_family hm hi (ε := (ε/2).toNNReal)
    (Real.toNNReal_pos.mpr (half_pos he))
  refine ⟨K,hK,hm',fun d hd t ht => ?_⟩
  have hl := ENNReal.toReal_mono (by finiteness) (hh (⟨d,hd⟩,⟨t,ht⟩))
  simpa only [measureReal_def,ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top,
    ENNReal.coe_toReal,Real.coe_toNNReal _ (half_pos he).le,add_halves] using! hl

end StableHeat.Selection
