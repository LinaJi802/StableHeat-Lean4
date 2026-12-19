import checks.RecordPayout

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

lemma payout_integral {b x : ℝ} {K : Measure Record} (hx : 0 < x)
    (he : ∀ᵐ R ∂K, 0 ≤ D.lastBalance (past 1 R) ∧
      D.weight * D.lastBalance (past 1 R) * logFromRecord b (past 1 R) = result b R) :
    (∫ R, logFromRecord b R ∂(K.map (past 1)).withDensity
      (fun r => ENNReal.ofReal (D.lastBalance r / x))) =
      (∫ R, result b R ∂K) / (D.weight*x) := by
  have hm := (D.lastBalance_read.div_const x).ennreal_ofReal
  have hm' : Measurable (fun r => (ENNReal.ofReal (D.lastBalance r / x)).toReal •
      logFromRecord b r) := hm.ennreal_toReal.smul (read_log b)
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ =>
    ENNReal.ofReal_lt_top),integral_map (mpast 1).aemeasurable
      hm'.aestronglyMeasurable,← integral_div]
  apply integral_congr_ae
  filter_upwards [he] with R hR
  rw [smul_eq_mul,ENNReal.toReal_ofReal (div_nonneg hR.1 hx.le),← hR.2]
  have hw := D.weight_pos
  field_simp
end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.payout_integral

