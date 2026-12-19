import checks.RandomOffset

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

lemma stopped_part (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (hs : ∀ w ∈ A, τ w ≤ t) : MeasurableSet[flow a t] A := by
  simpa only [inter_eq_self_of_subset_left (show A ⊆ {w | τ w ≤ t} from hs)] using hA.2 t

/-- On a cell where τ ≤ t ≤ τ+r, restarting at τ+r can be done by first restarting at t. -/
lemma stopped_cell (hτ : IsStoppingTime (flow a) τ) (hA : MeasurableSet[hτ.measurableSpace] A)
    (ht : 0 ≤ t) (hs : ∀ w ∈ A, τ w ≤ t)
    (hh : ∀ w ∈ A, t ≤ (τ w).untopD 0 + r) (hB : MeasurableSet B) :
    base a (A ∩ {w | recent ((τ w).untopD 0 + r) (N w) ∈ B}) =
      base a A * (base a).map N B := by
  classical
  let f := fun w => (τ w).untopD 0 + r - t
  let q := A.piecewise f (fun _ => -1)
  have hm : Measurable[hτ.measurableSpace] f :=
    ((hτ.measurable.untopD 0).add measurable_const).sub measurable_const
  have hq : Measurable[hτ.measurableSpace] q := hm.piecewise hA measurable_const
  have hi : Measurable[flow a t] q := by
    intro D hD
    by_cases h : -1 ∈ D
    · apply MeasurableSet.of_compl
      apply stopped_part hτ (hq hD).compl
      intro w hw
      have he : w ∈ A := by
        by_contra hg
        exact hw (show q w ∈ D by simpa [q,hg] using h)
      exact hs w he
    · apply stopped_part hτ (hq hD)
      intro w hw
      have he : w ∈ A := by
        by_contra hg
        exact h (by simpa [q,hg] using (show q w ∈ D from hw))
      exact hs w he
  have he (w) : 0 ≤ q w ↔ w ∈ A := by
    by_cases h : w ∈ A
    · simp [q,h,f,sub_nonneg.mpr (hh w h)]
    · simp [q,h]
  have hr := reset_offset ht hi hB
  rw [show {w | 0 ≤ q w} = A from Set.ext he,show {w | 0 ≤ q w ∧ recent (t+q w) (N w) ∈ B} =
      A ∩ {w | recent ((τ w).untopD 0 + r) (N w) ∈ B} by
    ext w
    simp only [mem_inter_iff,mem_ofPred_eq,he]
    exact and_congr_right (fun hw => by simp [q,hw,f])] at hr
  exact hr

end Details

end Manuscript

#print axioms Manuscript.Details.stopped_part
#print axioms Manuscript.Details.stopped_cell

