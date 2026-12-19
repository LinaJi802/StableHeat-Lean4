import checks.CellError

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}

def grid (T : ℝ) (l : ℕ) (r : ℝ × ℝ) := approx (step l) (cells T l) r

lemma average_delta (hf : Integrable f) (hh : 0 < h) (hr : ‖r‖ ≤ h) (hz : z ∈ covered h S) :
    ENNReal.ofReal |approx h S r f z - f z| ≤
      ENNReal.ofReal ((h^2)⁻¹) * localVariation f h z := by
  have hi : z ∈ cell h (index h z) := (cell_iff hh).mpr rfl
  have hu := (cell_value hf hh r (index h z) (f z)).trans (cell_delta f hr hi)
  have hv := mul_le_mul_right hu (ENNReal.ofReal ((h^2)⁻¹))
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀
    (pow_ne_zero 2 hh.ne'),ENNReal.ofReal_one,one_mul] at hv
  rw [approx,blocks,ite_eq_left (show index h z ∈ S from hz)]
  exact hv

theorem grid_error (hf : Integrable f) (hs : ∀ z ∉ band T, f z = 0)
    (hr : ‖r‖ ≤ step l) (z : ℝ × ℝ) :
    ENNReal.ofReal |grid T l r f z - f z| ≤
      (box l)ᶜ.indicator (fun y => ENNReal.ofReal |f y|) z +
        ENNReal.ofReal (((step l)^2)⁻¹) * localVariation f (step l) z := by
  by_cases h : z ∈ covered (step l) (cells T l)
  · exact (average_delta hf (step_pos l) hr h).trans le_add_self
  rw [grid,approx,blocks,ite_eq_right (show index (step l) z ∉ cells T l from h),zero_sub,abs_neg]
  by_cases hb : z ∈ box l
  · rw [hs z (fun hz => h (covers_band hz hb.2)),abs_zero,ENNReal.ofReal_zero]
    exact bot_le
  rw [indicator_of_mem (mem_compl hb)]
  exact le_self_add

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.average_delta
#print axioms Manuscript.Mesh.grid_error

