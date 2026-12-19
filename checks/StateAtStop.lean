import checks.StoppedInsertion

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Cloud Poisson SPDE
variable {a d v u x y z r t b s T R C : ℝ} {μ η : State} {ω : World} {p : Mark}
  {τ : World → WithTop ℝ} {A : Set World} {B : Set (Measure Mark)}

lemma finite_cover {x : WithTop ℝ} (hx : x ≠ ⊤) : ∃ n : ℕ, x ≤ ((n:ℝ) : WithTop ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (x.untop hx)
  exact ⟨n,by simpa only [WithTop.coe_untop] using WithTop.coe_le_coe.mpr hn⟩

lemma resumeState_meas (hτ : IsStoppingTime (flow a) τ) (d μ) :
    Measurable[hτ.measurableSpace] (resumeState a d μ τ) := by
  intro D hD
  refine ⟨?_,resumeState_at hτ hD d μ⟩
  classical
  let F := if μ ∈ D then {w | τ w = ⊤} else ∅
  have hf : MeasurableSet[⨆ t, flow a t] F := by
    unfold F
    split
    · exact hτ.measurableSet_eq_top'
    · exact @MeasurableSet.empty _ (⨆ t, flow a t)
  let U := resumeState a d μ τ ⁻¹' D
  have he : U = F ∪ ⋃ n : ℕ, U ∩ {w | τ w ≤ ((n:ℝ) : WithTop ℝ)} := by
    ext w
    by_cases h : τ w = ⊤
    · by_cases hμ : μ ∈ D <;> simp [U,F,resumeState,h,Cut.state_zero,hμ]
    · obtain ⟨n,hn⟩ := finite_cover h
      constructor
      · intro hw
        exact Or.inr (mem_iUnion.mpr ⟨n,hw,hn⟩)
      rintro (hw|hw)
      · by_cases hμ : μ ∈ D <;> simp [F,hμ,h] at hw
      · obtain ⟨k,hk,_⟩ := mem_iUnion.mp hw
        exact hk
  rw [show resumeState a d μ τ ⁻¹' D = _ from he]
  refine hf.union (MeasurableSet.iUnion fun n => ?_)
  exact le_iSup (flow a) (n:ℝ) _ (resumeState_at hτ hD d μ (n:ℝ))

lemma resume_again (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) :
    ∀ᵐ w ∂(base a).restrict A,
      Cut.Continuation a d μ w ((τ w).untopD 0) (resumeState a d μ τ w) (resumeNoise a τ w) := by
  filter_upwards [resume_points hτ hA ht,ae_restrict_of_ae (Cut.good ha hd μ),
    ae_restrict_mem (hτ.measurableSpace_le _ hA)] with w hw hg hm
  have hp := zero_lt_one.trans ha.1
  exact ⟨hp,untop_nonneg (ht w hm).1,hg.raw hp hd.le _,hw⟩

end Details

end Manuscript

#print axioms Manuscript.Details.finite_cover
#print axioms Manuscript.Details.resumeState_meas
#print axioms Manuscript.Details.resume_again

