import StableHeat.SPDE.Density

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

open Classical in
/-- The real limit when there is one, zero also on oscillating sequences. -/
def finiteLimit (f : ℕ → ℝ) : ℝ :=
  if Tendsto f atTop (𝓝 (liminf f atTop)) then liminf f atTop else 0

lemma finiteLimit_of_tendsto {f : ℕ → ℝ} {x : ℝ} (hf : Tendsto f atTop (𝓝 x)) :
    finiteLimit f = x := by
  simp [finiteLimit,hf.liminf_eq,hf]

lemma finiteLimit_of_divergent {f : ℕ → ℝ} (hf : ¬ ∃ x, Tendsto f atTop (𝓝 x)) :
    finiteLimit f = 0 := by
  exact ite_eq_right (fun h => hf ⟨_,h⟩)

lemma finiteLimit_meas {f : ℕ → Ω → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun w => finiteLimit (fun n => f n w) := by
  have hm := Measurable.liminf hf
  exact hm.ite (measurableSet_tendsto_fun (l := atTop) hf hm) measurable_const

lemma finiteLimit_nn {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) : 0 ≤ finiteLimit f := by
  by_cases h : ∃ x, Tendsto f atTop (𝓝 x)
  · obtain ⟨x,hx⟩ := h
    rw [finiteLimit_of_tendsto hx]
    exact ge_of_tendsto hx (.of_forall hf)
  rw [finiteLimit_of_divergent h]

end StableHeat.Restart

#print axioms StableHeat.Restart.finiteLimit_meas
#print axioms StableHeat.Restart.finiteLimit_of_tendsto
#print axioms StableHeat.Restart.finiteLimit_of_divergent
#print axioms StableHeat.Restart.finiteLimit_nn

