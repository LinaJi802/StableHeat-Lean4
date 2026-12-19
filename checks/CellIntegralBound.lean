import checks.GridError
import checks.MeanVariation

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

def gridCost (T : ℝ) (l : ℕ) (r : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :=
  ∫⁻ z, ENNReal.ofReal |grid T l r f z - f z| ∂strip T

def lost (l : ℕ) (f : ℝ × ℝ → ℝ) := ∫⁻ z in (box l)ᶜ, ENNReal.ofReal |f z|

lemma grid_cost (hm : Measurable f) (hf : Integrable f) (hs : ∀ z ∉ band T, f z = 0)
    (hr : ‖r‖ ≤ step l) :
    gridCost T l r f ≤ lost l f + ENNReal.ofReal ((step l ^ 2)⁻¹) *
      ∫⁻ z, localVariation f (step l) z := by
  rw [gridCost,← band_measure]
  have hm' : Measurable (fun z => ENNReal.ofReal |f z|) :=
    (continuous_abs.measurable.comp hm).ennreal_ofReal
  refine ((setLIntegral_le_lintegral _ _).trans (lintegral_mono (grid_error hf hs hr))).trans ?_
  rw [lintegral_add_left (hm'.indicator (box_meas l).compl),
    lintegral_indicator (box_meas l).compl,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact le_rfl

lemma lost_meas (hm : Measurable (uncurry U)) (l) : Measurable (fun w => lost l (U w)) :=
  (continuous_abs.measurable.comp hm).ennreal_ofReal.lintegral_prod_right'

theorem mean_grid [IsProbabilityMeasure P]
    (hm : Measurable (uncurry U)) (hi : ∀ᵐ w ∂P, Integrable (U w))
    (hs : ∀ w z, z ∉ band T → U w z = 0) (hr : ‖r‖ ≤ step l) (hε : 0 ≤ ε)
    (he : ∀ e ∈ neigh (step l), variation P U e ≤ ENNReal.ofReal ε) :
    (∫⁻ w, gridCost T l r (U w) ∂P) ≤
      (∫⁻ w, lost l (U w) ∂P) + ENNReal.ofReal (16*ε) := by
  refine (lintegral_mono_ae (hi.mono (fun w hw => grid_cost
    (hm.of_uncurry_left (x := w)) hw (hs w) hr))).trans ?_
  rw [lintegral_add_left (lost_meas hm l),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact add_le_add le_rfl (localVariation_cap hm (step_pos l) hε he)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.grid_cost
#print axioms Manuscript.Mesh.lost_meas
#print axioms Manuscript.Mesh.mean_grid

