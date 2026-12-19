import checks.RandomRestart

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

lemma next_probe (a : ℝ) (hB : MeasurableSet B) (hr : 0 ≤ r) :
    (∫⁻ w, B.indicator 1 (recent r (N w)) ∂base a) = (base a).map N B := by
  have hm : Measurable (fun w : World => recent r (N w)) :=
    random_recent measurable_id' measurable_const
  rw [← lintegral_map (measurable_one.indicator hB) hm,reset_law a hr,lintegral_indicator_one hB]

/-- An offset known at time t gives the same conditional law on the event that
    the offset is nonnegative. -/
lemma reset_offset (ht : 0 ≤ t) {q : World → ℝ} (hq : Measurable[flow a t] q)
    (hB : MeasurableSet B) :
    base a {w | 0 ≤ q w ∧ recent (t+q w) (N w) ∈ B} =
      base a {w | 0 ≤ q w} * (base a).map N B := by
  let ψ (x : ℝ) (w : World) : ℝ≥0∞ :=
    if 0 ≤ x then B.indicator 1 (recent x (N w)) else 0
  have hm : Measurable (uncurry ψ) :=
    Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((measurable_one.indicator hB).comp (random_recent measurable_snd measurable_fst))
      measurable_const
  have hh := hq.mono ((flow a).le _) le_rfl
  let D := {w | 0 ≤ q w}
  let F := {w | 0 ≤ q w ∧ recent (t+q w) (N w) ∈ B}
  have hD : MeasurableSet D := measurableSet_le measurable_const hh
  have hF : MeasurableSet F := hD.inter ((random_recent measurable_id' (measurable_const.add hh)) hB)
  calc
    _ = ∫⁻ w, ψ (q w) (future a t w) ∂base a := by
      rw [← lintegral_indicator_one hF]
      refine lintegral_congr_ae ?_
      filter_upwards [future_N a ht] with w hw
      by_cases h : 0 ≤ q w
      · unfold ψ
        rw [ite_eq_left h,hw,reset_twice _ _ h]
        by_cases hd : recent (t+q w) (N w) ∈ B
        · rw [indicator_of_mem (show w ∈ F from ⟨h,hd⟩),indicator_of_mem hd]
          rfl
        · rw [indicator_of_notMem (show w ∉ F from fun h' => hd h'.2),indicator_of_notMem hd]
      · simp [ψ,h,indicator,F]
    _ = ∫⁻ w, D.indicator (fun _ => (base a).map N B) w ∂base a := by
      rw [future_lintegral ht hq hm]
      apply lintegral_congr
      intro w
      by_cases h : 0 ≤ q w
      · rw [indicator_of_mem (show w ∈ D from h)]
        simpa only [ψ,ite_eq_left h] using next_probe a hB h
      · rw [indicator_of_notMem (show w ∉ D from h)]
        simp [ψ,h]
    _ = _ := by rw [lintegral_indicator_const hD,mul_comm]

end Details

end Manuscript

#print axioms Manuscript.Details.next_probe
#print axioms Manuscript.Details.reset_offset

