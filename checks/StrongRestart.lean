import checks.StateAtStop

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

lemma resume_joint {E : Type*} [MeasurableSpace E] {X : World → E}
    (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) (hX : Measurable[hτ.measurableSpace] X) :
    MeasurePreserving (fun w => (X w,resumeNoise a τ w)) ((base a).restrict A)
      ((((base a).restrict A).map X).prod (base a)) := by
  have hx := hX.mono hτ.measurableSpace_le le_rfl
  have hy := resume_meas hτ
  refine ⟨hx.prodMk hy,(Measure.prod_eq ?_).symm⟩
  intro U V hU hV
  rw [Measure.map_apply (hx.prodMk hy) (hU.prod hV),Measure.map_apply hx hU,
    Measure.restrict_apply (hx hU),Measure.restrict_apply ((hx.prodMk hy) (hU.prod hV))]
  have he := congrArg (fun m : Measure World => m V)
    (resume_law hτ ((hX hU).inter hA) (fun w hw => ht w hw.2))
  rw [Measure.map_apply hy hV,Measure.restrict_apply (hy hV),_root_.smul_apply,smul_eq_mul] at he
  rw [← he]
  congr 1
  ext w
  simp only [mem_inter_iff,mem_preimage,mem_prod]
  tauto

/-- The post-jump state and an independent, freshly shifted point measure
    give the entire trajectory after the stopping time on this same space. -/
theorem strong_restart (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ)
    (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : ∀ w ∈ A, (↑(0:ℝ) ≤ τ w ∧ τ w ≠ ⊤)) :
    Measurable[hτ.measurableSpace] (resumeState a d μ τ) ∧
    MeasurePreserving (fun w => (resumeState a d μ τ w,resumeNoise a τ w)) ((base a).restrict A)
      ((((base a).restrict A).map (resumeState a d μ τ)).prod (base a)) ∧
    ∀ᵐ w ∂(base a).restrict A,
      N (resumeNoise a τ w) = recent ((τ w).untopD 0) (N w) ∧
      (∀ t ≥ 0, Cut.state a d μ ((τ w).untopD 0 + t) w =
        Cut.state a d (resumeState a d μ τ w) t (resumeNoise a τ w)) ∧
      (∀ t > 0, ∀ y, Cut.density a d μ ((τ w).untopD 0 + t) w y =
        Cut.density a d (resumeState a d μ τ w) t (resumeNoise a τ w) y) ∧
      (∀ p : Mark, (τ w).untopD 0 < p.1 →
        Cut.bill a d (resumeState a d μ τ w) (resumeNoise a τ w) (rewind ((τ w).untopD 0) p) =
          Cut.bill a d μ w p) := by
  have hx := resumeState_meas hτ d μ
  refine ⟨hx,resume_joint hτ hA ht hx,?_⟩
  filter_upwards [resume_again ha hd μ hτ hA ht] with w hw
  exact ⟨hw.tail,fun _ h => hw.state_eq h,fun _ h => hw.density_eq h,fun _ h => hw.bill_eq h⟩

end Details

end Manuscript

#print axioms Manuscript.Details.resume_joint
#print axioms Manuscript.Details.strong_restart

