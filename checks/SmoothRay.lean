import checks.TightSnapshots

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE
variable {μ ν : SPDE.State} {t s x y T : ℝ} {q : ℚ} {n : ℕ} {φ ψ : ℝ → ℝ}
  {f : ℝ → SPDE.State} {S : Set ℝ} {l : Filter ℝ}

def rayBump (q : ℚ) (n : ℕ) : ContDiffBump ((q:ℝ)-radius n) :=
  ⟨radius n,radius n + step n,radius_pos n,lt_add_of_pos_right _ (step_pos n)⟩

def rayTest (q : ℚ) (n : ℕ) (x : ℝ) := rayBump q n x

lemma ray_smooth (q n) : SPDE.Test (rayTest q n) :=
  ⟨(rayBump q n).contDiff,(rayBump q n).hasCompactSupport⟩

lemma ray_eventually (q : ℚ) (x) : ∀ᶠ n in atTop,
    rayTest q n x = (Iic (q:ℝ)).indicator (1 : ℝ → ℝ) x := by
  rcases le_or_gt x (q:ℝ) with h|h
  · rw [indicator_of_mem (show x ∈ Iic (q:ℝ) from h)]
    filter_upwards [radius_top.eventually (eventually_ge_atTop ((q:ℝ)-x))]
      with n hn
    apply (rayBump q n).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq]
    change |x - ((q:ℝ)-radius n)| ≤ radius n
    exact abs_le.mpr (by constructor <;> linarith [radius_pos n])
  rw [indicator_of_notMem (show x ∉ Iic (q:ℝ) from not_le.mpr h)]
  filter_upwards [step_limit.eventually (gt_mem_nhds (sub_pos.mpr h))] with n hn
  apply (rayBump q n).zero_of_le_dist
  rw [Real.dist_eq]
  change radius n + step n ≤ |x - ((q:ℝ)-radius n)|
  exact (by linarith : radius n + step n ≤ x - ((q:ℝ)-radius n)).trans (le_abs_self _)

lemma ray_limit (μ : SPDE.State) (q : ℚ) :
    Tendsto (fun n => eval μ (rayTest q n)) atTop (𝓝 ((μ : Measure ℝ).real (Iic (q:ℝ)))) := by
  rw [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (ray_smooth q n).meas.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun _ => ?_) (ae_of_all _ fun x =>
      tendsto_const_nhds.congr' ((ray_eventually q x).mono fun _ he => he.symm))
  exact (Real.norm_of_nonneg (rayBump q n).nonneg).trans_le (rayBump q n).le_one

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.ray_smooth
#print axioms Manuscript.Mesh.ray_eventually
#print axioms Manuscript.Mesh.ray_limit

