import checks.SpatialMomentLimit
import checks.GaussianUnitary

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Sobolev
open StableHeat StableHeat.Form StableHeat.SPDE
open scoped ContDiff InnerProductSpace
variable {f g h k u v w φ : ℝ → ℝ}
variable {V : ℝ → ℝ} {x y : Space} {p q : graph} {s t C : ℝ}

theorem graph_moment (p : graph) :
    Budget m (fun t => (t * value p t)^2) (2 * ‖value p‖^2 + 4 * ‖slope p‖^2) := by
  have hh : p.val ∈ closure (core : Set Pair) := p.property
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp hh
  have hx : Tendsto (fun n => (z n).fst) atTop (𝓝 (value p)) :=
    ((WithLp.continuous_fst 2 Space Space).tendsto _).comp hl
  have hy : Tendsto (fun n => (z n).snd) atTop (𝓝 (slope p)) :=
    ((WithLp.continuous_snd 2 Space Space).tendsto _).comp hl
  obtain ⟨k,hk,hd⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  refine budget_of_limit (fun n => test_pair_moment _ (hz (k n)))
    ((measurable_id'.mul (Lp.stronglyMeasurable _).measurable).pow_const 2)
    (fun _ => sq_nonneg _) ?_
    (((hx.norm.pow 2).const_mul 2).add ((hy.norm.pow 2).const_mul 4) |>.comp hk.tendsto_atTop)
  filter_upwards [hd] with t ht
  exact (ht.const_mul t).pow 2

theorem graph_linear (p : graph) : MemLp (fun t => t * value p t) 2 m :=
  (memLp_two_iff_integrable_sq
    (measurable_id'.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable).mpr
    (graph_moment p).int

theorem flat_moment (p : graph) : Budget volume
    (fun t => (t * U (value p) t)^2) (2 * ‖value p‖^2 + 4 * ‖slope p‖^2) := by
  let f (t : ℝ) := t * value p t
  have hf := (gauge_mem_iff (measurable_id'.mul (Lp.stronglyMeasurable _).measurable)).mpr
    (graph_linear p)
  have hc : Budget volume (fun t => gauge f t ^ 2) (2 * ‖value p‖^2 + 4 * ‖slope p‖^2) :=
    ⟨ae_of_all _ fun _ => sq_nonneg _,
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf,
      (gauge_norm f).trans_le (graph_moment p).le⟩
  refine hc.transfer ?_
  filter_upwards [U_ae (value p)] with t ht
  rw [ht,gauge,gauge]
  unfold f
  ring

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.graph_moment
#print axioms Manuscript.Sobolev.graph_linear
#print axioms Manuscript.Sobolev.flat_moment

