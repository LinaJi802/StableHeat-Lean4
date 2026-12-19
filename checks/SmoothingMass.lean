import checks.HeatStrongOne
import checks.WeakByCompactness
import StableHeat.Statement.ReadDensity

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

open Physical Bands
open scoped StableHeat.Joint
variable {T s : ℝ} {n : ℕ} {f g : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {v : ℕ → ℝ × ℝ → ℝ}

lemma smooth_slice_bound (hf : Slice f) {h : ℝ} (hh : 0 < h) :
    ‖∫ x, |av h x f - f x|‖ ≤ 2 * ∫ x, f x := by
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _)),two_mul]
  calc
    _ ≤ ∫ x, (av h x f + f x) := by
      refine integral_mono ((av_slice hf hh).int.sub hf.int).abs
        ((av_slice hf hh).int.add hf.int) (fun x => ?_)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (av_nn hh hf.nn _),abs_of_nonneg (hf.nn _)])
    _ = _ := by rw [integral_add (av_slice hf hh).int hf.int,av_int hf hh]

lemma smooth_strip_integrable (hi : Integrable u (strip T)) (hm : Measurable (v n))
    (he : ∀ᵐ t ∂spanTime T, Slice (fun x => u (t,x)) ∧
      ∀ k x, v k (t,x) = av (mesh k) x (fun y => u (t,y))) :
    Integrable (v n) (strip T) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [he] with t ht
    simp_rw [ht.2 n]
    exact (av_slice ht.1 (mesh_pos n)).int
  apply hi.integral_prod_left.congr
  filter_upwards [he] with t ht
  simp_rw [ht.2 n,Real.norm_eq_abs,abs_of_nonneg (av_nn (mesh_pos n) ht.1.nn _)]
  exact (av_int ht.1 (mesh_pos n)).symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.smooth_slice_bound
#print axioms Manuscript.Mesh.smooth_strip_integrable

