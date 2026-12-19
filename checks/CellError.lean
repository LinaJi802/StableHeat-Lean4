import checks.AverageMass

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

lemma centered_average (hf : Integrable f) (hh : 0 < h) (r j) (u : ℝ) :
    h^2 * (average f h r j - u) = ∫ q in cell h j, f (q-r) - u := by
  have hi : Integrable (fun z => f (z-r)) :=
    (measurePreserving_sub_right volume r).integrable_comp_of_integrable hf
  have hu : IntegrableOn (fun _ => u) (cell h j) := integrableOn_const (cell_finite _ _).ne
  rw [integral_sub hi.integrableOn hu,setIntegral_const,measureReal_def,cell_volume hh,
    ENNReal.toReal_ofReal (sq_nonneg h),smul_eq_mul,mul_sub,average,
    mul_div_cancel₀ _ (sq_pos_of_pos hh).ne']

lemma cell_value (hf : Integrable f) (hh : 0 < h) (r j) (u : ℝ) :
    ENNReal.ofReal (h^2) * ENNReal.ofReal |average f h r j - u| ≤
      ∫⁻ q in cell h j, ENNReal.ofReal (|f (q-r) - u|) := by
  rw [← ENNReal.ofReal_mul (sq_nonneg h)]
  have he := congrArg abs (centered_average hf hh r j u)
  rw [abs_mul,abs_of_nonneg (sq_nonneg h)] at he
  rw [he]
  simpa only [Real.eNorm_eq_ofReal_abs] using
    eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (cell h j)) (fun q => f (q-r) - u)

def localVariation (f : ℝ × ℝ → ℝ) (h : ℝ) (z : ℝ × ℝ) :=
  ∫⁻ e in neigh h, ENNReal.ofReal |translatedDifference f e z|

lemma cell_delta (f) (hr : ‖r‖ ≤ h) (hz : z ∈ cell h j) :
    (∫⁻ q in cell h j, ENNReal.ofReal (|f (q-r) - f z|)) ≤ localVariation f h z := by
  let G := (neigh h).indicator fun e => ENNReal.ofReal |translatedDifference f e z|
  have he : localVariation f h z = ∫⁻ q, G (q - (r+z)) := by
    rw [lintegral_sub_right_eq_self,localVariation,← lintegral_indicator (neigh_meas _)]
  rw [he,← lintegral_indicator (cell_meas _ _)]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ cell h j
  · rw [indicator_of_mem hq,← sub_sub]
    simp only [G,indicator_of_mem (shift_neigh hr hz hq),translatedDifference,
      add_comm z,sub_add_cancel,le_refl]
  rw [indicator_of_notMem hq]
  exact bot_le

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.centered_average
#print axioms Manuscript.Mesh.cell_value
#print axioms Manuscript.Mesh.cell_delta

