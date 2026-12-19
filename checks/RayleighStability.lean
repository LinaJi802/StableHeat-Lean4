import checks.TrialGround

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
lemma cost_stability (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (he : ∀ x, StableHeat.W b x ≤ StableHeat.W a x + ε)
    (h : Form.H1 f v) (hn : normSq f = 1) :
    Form.cost (StableHeat.W b) f v ≤ Form.cost (StableHeat.W a) f v + ε := by
  have h₁ := integrable_cost (bounded_W ha) h.f_mem h.v_mem
  have h₂ := integrable_cost (bounded_W hb) h.f_mem h.v_mem
  have h₃ : Integrable (fun x => ε * f x ^ 2) m :=
    ((memLp_two_iff_integrable_sq h.f_mem.aestronglyMeasurable).mp h.f_mem).const_mul ε
  have hi : ∀ x, integrand (StableHeat.W b) f v x ≤
      integrand (StableHeat.W a) f v x + ε * f x ^ 2 := by
    intro x
    unfold integrand
    linarith only [mul_le_mul_of_nonneg_right (he x) (sq_nonneg (f x))]
  refine (integral_mono h₂ (h₁.add h₃) hi).trans_eq ?_
  simp only [Pi.add_apply]
  unfold normSq at hn
  rw [integral_add h₁ h₃,integral_const_mul,hn,mul_one]
  rfl

lemma lambda_upper (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (he : ∀ x, StableHeat.W b x ≤ StableHeat.W a x + ε) :
    Lambda b ≤ Lambda a + ε := by
  obtain ⟨f,v,h,hf,hv⟩ := (ground_simple ha).1.1
  rw [← hv]
  exact ((ground_simple hb).1.2 ⟨f,v,h,hf,rfl⟩).trans (cost_stability ha hb he h hf)

theorem lambda_dist (ha : a ∈ Ioo (1:ℝ) 2) (hb : b ∈ Ioo (1:ℝ) 2)
    (he : ∀ x, dist (StableHeat.W a x) (StableHeat.W b x) ≤ ε) :
    dist (Lambda a) (Lambda b) ≤ ε := by
  simp_rw [Real.dist_eq,abs_le] at he ⊢
  constructor
  · linarith only [lambda_upper ha hb (ε:=ε) (fun x => by linarith only [(he x).1])]
  linarith only [lambda_upper hb ha (ε:=ε) (fun x => by linarith only [(he x).2])]

theorem continuous_by_trial : ContinuousOn Lambda (Ioo (1:ℝ) 2) := by
  intro a ha
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.tendstoUniformly_iff.mp (actual_W_uniform ha)
      (ε/2) (half_pos hε))] with b hb he
  rw [dist_comm]
  exact (lambda_dist ha hb (fun x => (he x).le)).trans_lt (half_lt_self hε)

end Projection

end Manuscript

#print axioms Manuscript.Projection.cost_stability
#print axioms Manuscript.Projection.lambda_upper
#print axioms Manuscript.Projection.lambda_dist
#print axioms Manuscript.Projection.continuous_by_trial
