import checks.OperatorConjugation
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual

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

open TopologicalSpace

lemma separable_graph : SeparableSpace (↥graph) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology Pair :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Space Space).toHomeomorph.secondCountableTopology
  infer_instance

theorem hilbert_subsequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {z : ℕ → E} (hb : ∀ n, ‖z n‖ ≤ C) :
    ∃ u : E, ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ L : E →L[ℝ] ℝ, Tendsto (fun n => L (z (k n))) atTop (𝓝 (L u)) := by
  let S := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C
  have hc : IsCompact S := WeakDual.isCompact_closedBall _ _
  have : CompactSpace S := isCompact_iff_compactSpace.mp hc
  have : MetrizableSpace S := WeakDual.metrizable_of_isCompact ℝ E S hc
  let R := InnerProductSpace.toDual ℝ E
  have hz (n : ℕ) : StrongDual.toWeakDual (R (z n)) ∈ S := by
    change R (z n) ∈ Metric.closedBall (0 : StrongDual ℝ E) C
    rw [Metric.mem_closedBall,dist_zero_right,R.norm_map]
    exact hb n
  let Z : ℕ → S := fun n => ⟨_,hz n⟩
  obtain ⟨w,k,hk,hw⟩ := CompactSpace.tendsto_subseq Z
  refine ⟨R.symm (WeakDual.toStrongDual w.val),k,hk,?_⟩
  intro L
  obtain ⟨v,rfl⟩ := R.surjective L
  have ht := ((WeakDual.continuous_eval (f := fun x : S => x.val) continuous_subtypeVal v).tendsto w).comp hw
  change Tendsto (fun n => R (z (k n)) v) atTop (𝓝 (WeakDual.toStrongDual w.val v)) at ht
  have he (x y : E) : R x y = R y x := real_inner_comm y x
  simp_rw [he v]
  rw [R.apply_symm_apply]
  exact ht

end Sobolev

end Manuscript

#print axioms Manuscript.Sobolev.separable_graph
#print axioms Manuscript.Sobolev.hilbert_subsequence

