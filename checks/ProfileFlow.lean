import checks.ArbitraryLag

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Projection
open StableHeat StableHeat.Heat StableHeat.Form Details
open Sobolev (Space entry entry_ae scalar norm_ae)
open scoped ContDiff InnerProductSpace
variable {a b l r s t x y d A B C ε : ℝ} {f g h w u v ψ φ : ℝ → ℝ} {z q : Space}
lemma flow_limit (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 < t) (x) :
    Tendsto (fun s => functionV a (stepU a s) t x) atTop
      (𝓝 (functionV a (StableHeat.F a) t x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_decay ha) (ε/2) (half_pos hε)]
    with s hs
  have hb (y) : |deficit a s y| ≤ ε/2 := by
    have h := hs y
    rw [dist_comm,Real.dist_eq,sub_zero] at h
    exact h.le
  obtain ⟨hn,h⟩ := profile_comparison ha ht s x
  rw [dist_comm,Real.dist_eq,abs_of_nonneg hn]
  exact (h.trans ((le_abs_self _).trans (P_bound hb t x))).trans_lt (half_lt_self hε)

theorem profile_lag (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (x) :
    StableHeat.F a x = exp (A*p a) *
      functionV a (StableHeat.F a) (exp A-1) (√(exp A)*x) := by
  have h : Tendsto (fun t => stepU a (t+A) x) atTop (𝓝 (StableHeat.F a x)) :=
    ((actual_point_limit ha x).comp (mass_limit ha)).comp (tendsto_atTop_add_const_right _ A tendsto_id)
  simp_rw [step_lag ha hA] at h
  exact tendsto_nhds_unique h ((flow_limit ha (lag_pos hA) _).const_mul _)

theorem free_kernel (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (t x) :
    deficit a (t+A) x ≤ exp (A*p a) * P (exp A-1) (deficit a t) (√(exp A)*x) := by
  rw [deficit,step_lag ha hA,profile_lag ha hA x,← mul_sub]
  exact mul_le_mul_of_nonneg_left (profile_comparison ha (lag_pos hA) t _).2 (exp_pos _).le

theorem explicit_kernel (ha : a ∈ Ioo (1:ℝ) 2) (hA : 0 < A) (t x) :
    deficit a (t+A) x ≤ exp (A*p a) *
      ∫ y, Heat.K (exp A-1) (y-exp (A/2)*x) * deficit a t y := by
  rw [exp_half,← P_density (deficit_continuous ha t).measurable (lag_pos hA)]
  exact free_kernel ha hA _ _

end Projection

end Manuscript

#print axioms Manuscript.Projection.flow_limit
#print axioms Manuscript.Projection.profile_lag
#print axioms Manuscript.Projection.free_kernel
#print axioms Manuscript.Projection.explicit_kernel

