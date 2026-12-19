import checks.UniformRadii

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}

lemma box_unit : spacetime box ≤ 1 := by
  rw [box_mass,ENNReal.ofReal_le_one]
  norm_num

lemma heat_budget (hR : screensTails μ B R) (n : ℕ) :
    (∫⁻ v in box, Cut.diffuse v.1 μ (tailBox R n)ᶜ ∂spacetime) ≤
      ((B * budget n : ℝ≥0) : ℝ≥0∞) * budget n := by
  refine (setLIntegral_mono' box_meas (g := fun _ => ((B * budget n : ℝ≥0) : ℝ≥0∞) * budget n)
    (fun v hv => ((diffuse_two (box_time hv) μ) _).trans (hR n))).trans ?_
  rw [setLIntegral_const]
  exact mul_le_of_le_one_right' box_unit

theorem dyadic_heat (μ : State) (hc : 0 < c) (a : ℝ) (J : ℕ) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop atTop ∧
      screensTails μ (c/2 * rarity a J).toNNReal R ∧
      ∀ n : ℕ, (∫⁻ v in box, Cut.diffuse v.1 μ (tailBox R n)ᶜ ∂spacetime) ≤
      ENNReal.ofReal (c/2 * (grid J) ^ ρ a (Lambda a) * (2:ℝ)⁻¹ ^ (2*(n+1))) := by
  have hp : 0 < c/2 * rarity a J := mul_pos (div_pos hc two_pos) (rarity_pos ..)
  obtain ⟨R,h₁,h₂,h₃⟩ := heat_radii μ (Real.toNNReal_pos.mpr hp)
  refine ⟨R,h₁,h₂,h₃,fun n => (heat_budget h₃ n).trans_eq ?_⟩
  rw [← ENNReal.coe_mul,← ENNReal.ofReal_coe_nnreal]
  congr 1
  rw [NNReal.coe_mul,NNReal.coe_mul,Real.coe_toNNReal _ hp.le,mul_assoc,mul_comm 2 (n+1),
    pow_mul,sq]
  simp [rarity,budget]

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.heat_budget
#print axioms StableHeat.Selection.Randomized.dyadic_heat

