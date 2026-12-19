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

def diffAt (U : Ω → ℝ × ℝ → ℝ) (e : ℝ × ℝ) (p : Ω × ℝ × ℝ) :=
  ENNReal.ofReal |translatedDifference (U p.1) e p.2|

lemma diff_meas (hm : Measurable (uncurry U)) :
    Measurable (uncurry (diffAt U)) :=
  (continuous_abs.measurable.comp
    ((hm.comp (measurable_snd.fst.prodMk (measurable_snd.snd.add measurable_fst))).sub
      (hm.comp measurable_snd))).ennreal_ofReal

variable [IsProbabilityMeasure P]

lemma variation_integral (hm : Measurable (uncurry U)) (h) :
    (∫⁻ w, ∫⁻ z, localVariation (U w) h z ∂volume ∂P) =
      ∫⁻ e in neigh h, variation P U e := by
  have hx : Measurable (fun p : Ω × ℝ × ℝ =>
      ∫⁻ e in neigh h, diffAt U e p) :=
    ((diff_meas hm).comp measurable_swap).lintegral_prod_right'
  refine Eq.trans (lintegral_prod _ hx.aemeasurable (μ := P) (ν := volume)).symm ?_
  rw [lintegral_lintegral_swap (f := fun p e => diffAt U e p) ((diff_meas hm).comp measurable_swap).aemeasurable]
  exact lintegral_congr fun e =>
    lintegral_prod_symm _ (show Measurable (diffAt U e) from
      (diff_meas hm).of_uncurry_left).aemeasurable

lemma localVariation_cap (hm : Measurable (uncurry U)) (hh : 0 < h) (hε : 0 ≤ ε)
    (he : ∀ e ∈ neigh h, variation P U e ≤ ENNReal.ofReal ε) :
    ENNReal.ofReal ((h^2)⁻¹) * (∫⁻ w, ∫⁻ z, localVariation (U w) h z ∂volume ∂P) ≤
      ENNReal.ofReal (16*ε) := by
  rw [variation_integral hm]
  refine le_trans (mul_le_mul_right (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ε)
    ((ae_restrict_mem (neigh_meas h)).mono he)) _) ?_
  rw [setLIntegral_const,neigh_volume hh,← ENNReal.ofReal_mul hε,
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.diff_meas
#print axioms Manuscript.Mesh.variation_integral
#print axioms Manuscript.Mesh.localVariation_cap

