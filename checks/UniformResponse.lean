import StableHeat.Heat.Response

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat
variable {a t T x y c B s h δ : ℝ} {f g : ℝ → ℝ} {n : ℕ}

theorem uniform_response (hg : Data g) (ha : a ∈ Ioo (1:ℝ) 2) (T : ℝ) :
    TendstoUniformlyOn
      (fun (δ : ℝ) (z : ℝ × ℝ) => functionV a (fun y => δ*g y) z.1 z.2 / δ)
      (fun z => P z.1 g z.2) (𝓝[>] 0) (Icc 0 T ×ˢ univ) := by
  obtain ⟨B,hb⟩ := hg.bound
  have hB := (abs_nonneg _).trans (hb 0)
  have hp := sub_pos.mpr ha.1
  have hl : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hv := (hl.rpow_const (Or.inr hp.le)).mul_const (B^a*T)
  rw [zero_rpow hp.ne',zero_mul] at hv
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [hv.eventually (gt_mem_nhds he),self_mem_nhdsWithin] with δ hδ hd
  intro z hz
  rw [Real.dist_eq]
  exact (hg.response_bound ha hd hb hz.1.1 z.2).trans_lt
    ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hz.1.2 (rpow_nonneg hB a))
      (rpow_nonneg (le_of_lt (show 0 < δ from hd)) _)).trans_lt hδ)

theorem sequential_response (h : Data g) (ha : a ∈ Ioo (1:ℝ) 2) {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hl : Tendsto d atTop (𝓝 0)) (ht : 0 ≤ t) (x) :
    Tendsto (fun n => functionV a (fun y => d n*g y) t x / d n) atTop (𝓝 (P t g x)) :=
  ((uniform_response h ha t).tendsto_at (x := (t,x)) ⟨⟨ht,le_rfl⟩,mem_univ _⟩).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl,.of_forall hd⟩)

end Details

end Manuscript

#print axioms Manuscript.Details.uniform_response
#print axioms Manuscript.Details.sequential_response

