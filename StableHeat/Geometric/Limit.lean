import StableHeat.Geometric.Action

/-! Removing the positive offset and the difference quotient together.
The truncation by the desired loss implements Fatou's inequality at
points where a pre-jump factor is zero. -/
noncomputable section
namespace StableHeat.Geometric
open Set Real Filter Topology MeasureTheory SPDE
open Jet (Vec)
abbrev Slots := Bool × Bool

def m (b : Bool) (x : Vec Slots) := value (x (b,false)) (x (b,true))
def defect (x j : Vec Slots) := gap (m false x) (m true x) (m false (x+j)) (m true (x+j))
def ztest (δ : ℝ) (b : Bool) := test δ (b,false) (b,true)
def shifted (δ : ℝ) (x j : Vec Slots) := loss (ztest δ false) (ztest δ true) x j

lemma defect_nn (x j) : 0 ≤ defect x j := gap_nn _ _ _ _
lemma shifted_nn (δ x j) : 0 ≤ shifted δ x j := gap_nn _ _ _ _
lemma m_nn {x : Vec Slots} (hx : 0 ≤ x) (b : Bool) : 0 ≤ m b x :=
  mul_nonneg (exp_pos _).le (hx _)

lemma trunc_limit {x : Vec Slots} (hx : 0 ≤ x) (j : Vec Slots) :
    Tendsto (fun n => min (shifted (mesh n) x j) (defect x j)) atTop
      (𝓝 (defect x j)) := by
  have h (b : Bool) (v : Vec Slots) :
      Tendsto (fun n => (ztest (mesh n) b).val v) atTop (𝓝 (m b v)) := by
    simp only [ztest,test_val,m]
    exact mval_limit mesh_pos (mesh_limit.mono_right nhdsWithin_le_nhds) _ _
  rcases (m_nn hx false).eq_or_lt with h₁|h₁
  · have he : defect x j = 0 := by rw [defect,← h₁,gap_zero_l]
    simp only [he,min_eq_right (shifted_nn _ _ _)]
    exact tendsto_const_nhds
  rcases (m_nn hx true).eq_or_lt with h₂|h₂
  · have he : defect x j = 0 := by rw [defect,← h₂,gap_zero_r]
    simp only [he,min_eq_right (shifted_nn _ _ _)]
    exact tendsto_const_nhds
  have hl : Tendsto (fun n => shifted (mesh n) x j) atTop (𝓝 (defect x j)) :=
    gap_limit h₁ h₂ (h _ _) (h _ _) (h _ _) (h _ _)
  simpa only [min_self] using hl.min (tendsto_const_nhds (x := defect x j))

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} {x j : Z → Vec Slots} {C : ℝ}

lemma defect_meas (hx : Measurable x) (hj : Measurable j) :
    Measurable (fun z => defect (x z) (j z)) := by
  have h (b) : Measurable (m b) := by unfold m value; fun_prop
  exact gap_meas ((h _).comp hx) ((h _).comp hx) ((h _).comp (hx.add hj)) ((h _).comp (hx.add hj))

lemma shifted_meas (hx : Measurable x) (hj : Measurable j) (δ) :
    Measurable (fun z => shifted δ (x z) (j z)) := by
  have h (b) : Measurable (ztest δ b).val := test_meas _ _ _
  exact gap_meas ((h _).comp hx) ((h _).comp hx) ((h _).comp (hx.add hj)) ((h _).comp (hx.add hj))

theorem remove (hx : Measurable x) (hj : Measurable j) (hn : ∀ᵐ z ∂ν, 0 ≤ x z)
    (h : ∀ δ > 0, Integrable (fun z => shifted δ (x z) (j z)) ν ∧
      (∫ z, shifted δ (x z) (j z) ∂ν) ≤ δ+C) :
    Integrable (fun z => defect (x z) (j z)) ν ∧ (∫ z, defect (x z) (j z) ∂ν) ≤ C := by
  let f n z := min (shifted (mesh n) (x z) (j z)) (defect (x z) (j z))
  have he n := h _ (mesh_pos n)
  have hp (n z) : 0 ≤ f n z := le_min (shifted_nn _ _ _) (defect_nn _ _)
  have hi (n) : Integrable (f n) ν := by
    refine (he n).1.mono'
      ((shifted_meas hx hj _).min (defect_meas hx hj)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hp n z)]
    exact min_le_left _ _
  have hl : ∀ᵐ z ∂ν, Tendsto (fun n => f n z) atTop (𝓝 (defect (x z) (j z))) :=
    hn.mono fun _ hw => trunc_limit hw _
  have hb (n) : (∫ z, f n z ∂ν) ≤ mesh n + C :=
    (integral_mono (hi n) (he n).1 (fun _ => min_le_left _ _)).trans (he n).2
  have hu (n) : mesh n ≤ 1 := by
    unfold mesh; simp
    exact inv_le_one_of_one_le₀ (by simp)
  have ht := (StableHeat.fatou_bound hi (fun n => ae_of_all _ (hp n)) hl
    (fun n => (hb n).trans (add_le_add (hu n) le_rfl))).1
  refine ⟨ht,?_⟩
  have hlim := tendsto_integral_of_dominated_convergence _ (fun n => (hi n).aestronglyMeasurable)
    ht (fun n => ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hp n z)]; exact min_le_right _ _) hl
  simpa using le_of_tendsto_of_tendsto' hlim
    ((mesh_limit.mono_right nhdsWithin_le_nhds).add_const C) hb

end StableHeat.Geometric
