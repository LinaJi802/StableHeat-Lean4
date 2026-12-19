import checks.RecordPayout
import checks.LawOnAnInterval

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}

open Growth
variable {m₀ : ℝ} {H : Twin N μ η X Y u v} [IsProbabilityMeasure P]
  {I Z : Type*} [MeasurableSpace I] [MeasurableSpace Z] {B : Ω → I} {V : Ω → Z}
  {f : I → ℝ} {g : Z → ℝ}
local notation "Q₀" => shifted P X Y m₀

namespace Zoom
variable (D : Zoom a)

lemma payout_on_record (H : Twin N μ η X Y u v) (ht : D.S+D.h ≤ 1)
    (hb : Measurable B) (b : ℝ) :
    ∀ᵐ i ∂P.map B, ∀ᵐ R ∂branch (D.noise N) (D.path X) (D.path Y) B i,
      0 ≤ D.lastBalance (past 1 R) ∧
      D.weight * D.lastBalance (past 1 R) * logFromRecord b (past 1 R) = result b R := by
  have hv := mencode (D.noise N) (D.observed H.high.adapted) (D.observed H.low.adapted)
  apply transfer_ae hv hb
  refine (ae_map_iff hv.aemeasurable ?_).mpr ?_
  · exact MeasurableSet.inter
      (measurableSet_le (measurable_const (a := (0:ℝ))) (D.lastBalance_read.comp (mpast 1)))
      (measurableSet_eq_fun (((measurable_const (a := D.weight)).mul (D.lastBalance_read.comp (mpast 1))).mul
        ((read_log b).comp (mpast 1))) (mresult b))
  filter_upwards [H.capital_nn ⟨add_nonneg D.hS D.hh.le,ht⟩,
    (D.randomTwin H ht).weighted_eq b] with w hw he
  change 0 ≤ (D.lastBalance ∘ D.fragment N X Y) w ∧
    D.weight * (D.lastBalance ∘ D.fragment N X Y) w * (logFromRecord b ∘ D.fragment N X Y) w = _
  rw [← D.fragment_last,D.fragment_log]
  change _ ∧ _ = (result b ∘ encode (D.noise N) (D.path X) (D.path Y)) w
  rw [he,D.weighted_eq]
  exact ⟨hw,mul_assoc _ _ _⟩
end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.payout_on_record

