import checks.DelayedGrid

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
variable {δ : ℝ} {F : Ω → Lone T}

lemma truncation_distance (l : ℕ) (X : Lone T) :
    dist (truncate l X) X = ∫ z, |min (X z) (l:ℝ) - X z| ∂strip T := by
  rw [distance_formula,Loeb.delta]
  exact integral_congr_ae ((truncate_ae X l).mono fun _ hz => by simp only [hz])

lemma truncation_limit (X : Lone T) :
    Tendsto (fun l => dist (truncate l X) X) atTop (𝓝 0) := by
  simp_rw [truncation_distance]
  rw [← integral_zero (ℝ × ℝ) ℝ (μ := strip T)]
  refine tendsto_integral_of_dominated_convergence (fun z => 2 * |X z|)
    (fun l => ((truncate_int X l).sub (L1.integrable_coeFn X)).abs.aestronglyMeasurable)
    ((L1.integrable_coeFn X).abs.const_mul _)
    (fun l => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs,abs_abs,two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_min_nat _ _) le_rfl)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (X z))]
    with l hl
  simp [min_eq_left hl]

lemma delayed_unclipped (X : Lone T) :
    Tendsto (fun l => operator T l (previous l) X) atTop (𝓝 X) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [grid_limit (extend_meas X) (extend_int X)
    (T := T) (fun _ hz => indicator_of_notMem hz _) (half_pos he)] with l hl
  refine lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal_iff (half_pos he).le).mp ?_)
    (half_lt_self he)
  rw [operator_distance]
  exact hl _ (previous_norm l).le

theorem delayed_limit (X : Lone T) :
    Tendsto (fun l => delayed l X) atTop (𝓝 X) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hh := (tendsto_iff_dist_tendsto_zero.mp (delayed_unclipped X)).add (truncation_limit X)
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg) (fun l => ?_)
  exact (dist_triangle _ (truncate l X) _).trans (add_le_add (truncate_contract _ _ l) le_rfl)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.truncation_distance
#print axioms Manuscript.Mesh.truncation_limit
#print axioms Manuscript.Mesh.delayed_unclipped
#print axioms Manuscript.Mesh.delayed_limit

