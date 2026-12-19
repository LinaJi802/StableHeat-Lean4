import checks.FiniteRankAverage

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
variable {X Y : Joint.Lone T}

lemma strip_ae (T) : ∀ᵐ z ∂strip T, z ∈ band T := by
  rw [← band_measure]
  exact ae_restrict_mem (band_meas T)

lemma operator_distance (X : Lone T) (l r) :
    ENNReal.ofReal (dist (operator T l r X) X) = gridCost T l r (extend X) := by
  have hi : Integrable (fun z => |operator T l r X z - X z|) (strip T) := ((L1.integrable_coeFn (operator T l r X)).sub (L1.integrable_coeFn X)).abs
  rw [distance_formula,Loeb.delta,ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => abs_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [operator_ae X l r,extend_ae X] with z hz he
  simp only [hz,he]

lemma gridCost_congr (he : f =ᵐ[volume] g) (T l r) :
    gridCost T l r f = gridCost T l r g := by
  unfold gridCost
  rw [grid_congr he]
  exact lintegral_congr_ae ((he.filter_mono (ae_mono (strip_le T))).mono fun _ hx => by simp only [hx])

lemma packed_error (hf : Integrable f (strip T)) (l r) :
    ENNReal.ofReal (dist (operator T l r (pack T f)) (pack T f)) =
      gridCost T l r ((band T).indicator f) :=
  (operator_distance _ _ _).trans (gridCost_congr (extend_pack hf) _ _ _)

lemma packed_mass (hf : Integrable f (strip T)) :
    ENNReal.ofReal ‖pack T f‖ = ∫⁻ z, ENNReal.ofReal |f z| ∂strip T := by
  rw [L1.norm_eq_integral_norm,ofReal_integral_eq_lintegral_ofReal
    (L1.integrable_coeFn (pack T f)).norm (ae_of_all _ fun _ => norm_nonneg _)]
  exact lintegral_congr_ae ((pack_coe hf).mono fun _ hz => by simp only [hz,Real.norm_eq_abs])

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.operator_distance
#print axioms Manuscript.Mesh.gridCost_congr
#print axioms Manuscript.Mesh.packed_error
#print axioms Manuscript.Mesh.packed_mass

