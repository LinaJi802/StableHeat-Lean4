import checks.SmoothingMass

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

theorem smooth_strip_limit (hi : Integrable u (strip T)) (hm : ∀ n, Measurable (v n))
    (he : ∀ᵐ t ∂spanTime T, Slice (fun x => u (t,x)) ∧
      ∀ k x, v k (t,x) = av (mesh k) x (fun y => u (t,y))) :
    Tendsto (fun n => pack T (v n)) atTop (𝓝 (pack T u)) := by
  have hv n := smooth_strip_integrable hi (hm n) he
  let F := fun n (t : ℝ) => ∫ x, |v n (t,x) - u (t,x)|
  have hF (n) : Integrable (F n) (spanTime T) :=
    ((hv n).sub hi).abs.integral_prod_left
  have ht : Tendsto (fun n => ∫ t, F n t ∂spanTime T) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂spanTime T)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => 2 * ∫ x, u (s,x))
      (fun n => (hF n).aestronglyMeasurable) (hi.integral_prod_left.const_mul 2) ?_ ?_
    · intro n
      filter_upwards [he] with t ht
      unfold F
      simp_rw [ht.2 n]
      exact smooth_slice_bound ht.1 (mesh_pos n)
    filter_upwards [he] with t ht
    unfold F
    simp_rw [ht.2]
    exact (av_L1 ht.1).comp mesh_limit
  rw [integral_zero] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  apply ht.congr
  intro n
  rw [pack_dist (hv n) hi]
  exact (integral_prod _ ((hv n).sub hi).abs).symm

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.smooth_strip_limit

