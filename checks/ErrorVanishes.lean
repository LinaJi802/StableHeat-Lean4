import checks.UniformDeficit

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
lemma max_nonneg (ha : a ∈ Ioo (1:ℝ) 2) (t) : 0 ≤ maximumError a t :=
  (abs_nonneg _).trans (le_ciSup (error_bounded ha t) 0)

lemma max_upper (ha : a ∈ Ioo (1:ℝ) 2) (h : ∀ x, deficit a t x ≤ B) :
    maximumError a t ≤ B^(a-1) := by
  apply ciSup_le
  intro x
  obtain ⟨hn,he⟩ := remainder_estimate ha t x
  rw [abs_of_nonneg hn]
  exact he.trans (Real.rpow_le_rpow (deficit_nonneg ha t x) (h x) (sub_nonneg.mpr ha.1.le))

theorem max_limit (ha : a ∈ Ioo (1:ℝ) 2) :
    Tendsto (maximumError a) atTop (𝓝 0) := by
  have hpow : Tendsto (fun δ : ℝ => δ^(a-1)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [id,zero_rpow (sub_pos.mpr ha.1).ne'] using
      this.rpow_const (p:=a-1) (.inr (sub_nonneg.mpr ha.1.le))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,he⟩ := (hs.and (hpow.eventually (gt_mem_nhds hε))).exists
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform_decay ha) δ hδ] with t ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (max_nonneg ha t)]
  refine lt_of_le_of_lt (max_upper ha (B:=δ) (fun x => ?_)) he
  have h := ht x
  rw [dist_comm,Real.dist_eq,sub_zero] at h
  exact (le_abs_self _).trans h.le

lemma half_late (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ S ≥ (0:ℝ), ∀ t ≥ S, maximumError a t ≤ decayRate a/2 := by
  exact (eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    ((max_limit ha).eventually (ge_mem_nhds (half_pos (decay_pos ha)))))).imp
    fun S h => ⟨(h S le_rfl).1,fun t ht => (h t ht).2⟩

end Projection

end Manuscript

#print axioms Manuscript.Projection.max_nonneg
#print axioms Manuscript.Projection.max_upper
#print axioms Manuscript.Projection.max_limit
#print axioms Manuscript.Projection.half_late

