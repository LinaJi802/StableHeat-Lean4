import checks.SpectrumByEnergy
import StableHeat.Density.Small

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}

open StableHeat.Shooting

lemma top_data (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (y) :
    Data (infiniteTest a s y) := by
  have hm : Continuous (StableHeat.F a) := by
    rw [F_eq ha]; exact (canonical a ha).C2.continuous
  have hn (x) : 0 ≤ infiniteTest a s y x := by
    rw [infiniteTest,F_eq ha]
    exact mul_nonneg (rpow_nonneg hs.le _) ((canonical a ha).pos _).le
  refine ⟨BB.of_nonneg (by unfold infiniteTest; fun_prop) hn
    (C := s^(-p a)*StableHeat.F a 0) (fun x => ?_),hn⟩
  rw [infiniteTest,F_eq ha]
  exact mul_le_mul_of_nonneg_left ((canonical a ha).le_center (canonical_even ha) _)
    (rpow_nonneg hs.le _)

lemma source_tends (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (y x) :
    Tendsto (fun L : ℝ => diracTest a L s y x) atTop (𝓝 (infiniteTest a s y x)) := by
  have he := (actual_point_limit ha ((x-y)/√s)).comp
    (tendsto_id.atTop_mul_const (rpow_pos_of_pos hs (γ a)))
  apply (he.const_mul (s^(-p a))).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  exact (point_scaling ha hL hs _).symm

theorem laplace_tends (ha : a ∈ Ioo (1:ℝ) 2) (hs : 0 < s) (y) (μ : SPDE.State) :
    Tendsto (fun L : ℝ => transform (diracTest a L s y) μ) atTop
      (𝓝 (transform (infiniteTest a s y) μ)) := by
  obtain ⟨B,hb⟩ := (top_data ha hs y).bound
  apply Real.continuous_exp.continuousAt.tendsto.comp
  apply Tendsto.neg
  unfold SPDE.eval
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const _) (ae_of_all _ (source_tends ha hs y))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
    exact (dirac_data ha hL hs y).meas.aestronglyMeasurable
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg ((dirac_data ha hL hs y).nn _)]
  exact (dirac_le_infinite ha hL hs x y).trans ((le_abs_self _).trans (hb _))

end Details

end Manuscript

#print axioms Manuscript.Details.top_data
#print axioms Manuscript.Details.source_tends
#print axioms Manuscript.Details.laplace_tends

