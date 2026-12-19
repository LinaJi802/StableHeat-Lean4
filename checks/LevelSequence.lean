import checks.CutoffLevel
import Mathlib.Probability.Process.LocalProperty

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
open Cut
variable {n k : ℕ}


def nnStop (τ : World → WithTop ℝ) (w : World) : WithTop ℝ≥0 :=
  WithTop.map Real.toNNReal (τ w)

lemma nnStop_le (τ w) (r : ℝ≥0) :
    nnStop τ w ≤ r ↔ τ w ≤ ((r:ℝ) : WithTop ℝ) := by
  unfold nnStop
  cases τ w with
  | top => exact iff_of_false (WithTop.coe_lt_top r).not_ge (WithTop.coe_lt_top (r:ℝ)).not_ge
  | coe t => rw [WithTop.map_coe,WithTop.coe_le_coe,WithTop.coe_le_coe,
      Real.toNNReal_le_iff_le_coe]

lemma nnStop_mono : Monotone nnStop := by
  intro σ ρ h w
  rcases eq_or_ne (nnStop ρ w) ⊤ with he|he
  · exact he.symm ▸ le_top
  obtain ⟨t,ht⟩ : ∃ t : ℝ≥0, nnStop ρ w = t := ⟨_,(WithTop.coe_untop _ he).symm⟩
  rw [ht,nnStop_le]
  exact (h w).trans ((nnStop_le ρ w t).mp ht.le)

lemma nnStop_stopping (hτ : IsStoppingTime (flow a) τ) :
    IsStoppingTime (HalfLine.shorten (flow a)) (nnStop τ) := by
  intro r
  simp only [nnStop_le]
  exact hτ r

lemma levels_localize (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) :
    IsLocalizingSequence (HalfLine.shorten (flow a))
      (fun k => nnStop (massLevel a d μ k)) (base a) where
  isStoppingTime := fun k => nnStop_stopping (massLevel_stopping a d μ k)
  tendsto_top := by
    filter_upwards [good ha hd μ] with w hw
    refine tendsto_order.mpr ⟨fun r hr => ?_,fun r hr => (hr.not_ge le_top).elim⟩
    lift r to ℝ≥0 using hr.ne
    filter_upwards [(massLevel_limit hw (zero_lt_one.trans ha.1) hd.le).2 r] with k hk
    exact lt_of_not_ge (fun h => hk.not_ge ((nnStop_le _ _ _).mp h))
  mono := ae_of_all _ fun w i j h => nnStop_mono (fun ω => massLevel_mono _ _ _ ω h) w

lemma levels_exact (τ : World → WithTop ℝ) (a d μ k) :
    stoppedProcess (fun t : ℝ≥0 => held a d μ τ t) (nnStop (massLevel a d μ k)) =
      (fun t : ℝ≥0 => held a d μ (fun w => min (τ w) (massLevel a d μ k w)) t) := by
  funext r w
  by_cases he : massLevel a d μ k w ≤ (↑(r:ℝ) : WithTop ℝ)
  · rw [stoppedProcess_eq_of_ge ((nnStop_le _ _ r).mpr he)]
    obtain ⟨v,s⟩ : ∃ v : ℝ, massLevel a d μ k w = ↑v := ⟨_,(coe_time_le he).1⟩
    have hn := massLevel_nn a d μ k w
    rw [s,WithTop.coe_le_coe] at hn
    simp only [held,resumeState,capAt,nnStop,min_assoc,min_eq_left he]
    rw [s,WithTop.map_coe,show (↑v.toNNReal : WithTop ℝ≥0).untopA = v.toNNReal by rfl,Real.coe_toNNReal _ hn]
  · have he' : (r : WithTop ℝ≥0) < nnStop (massLevel a d μ k) w :=
      lt_of_not_ge (mt (nnStop_le _ _ _).mp he)
    rw [stoppedProcess_eq_of_le he'.le]
    simp only [held,resumeState,capAt,min_assoc,min_eq_right (le_of_not_ge he)]

end Details

end Manuscript

#print axioms Manuscript.Details.nnStop_le
#print axioms Manuscript.Details.nnStop_mono
#print axioms Manuscript.Details.nnStop_stopping
#print axioms Manuscript.Details.levels_localize
#print axioms Manuscript.Details.levels_exact

