import checks.QuantilePair
import checks.GeometricStatement
import checks.Contract

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Marks
open StableHeat

open Selection (chart quant left mid half offset half_end left_pos radius_pos)
open Selection.Randomized (fullBand fullBand_eq)
variable {a w z : ℝ} {J : ℕ}

theorem levy_segment (ha : a ∈ Ioo (1:ℝ) 2) {Z : ℝ} (hZ : 0 < Z) (hz : 0 < z) :
    levy a (Icc Z z) =
      ENNReal.ofReal (Selection.factor a Z) * ENNReal.ofReal (1 - chart a Z z) := by
  have hp := zero_lt_one.trans ha.1
  have hc := Selection.chart_pos a hZ hz
  have he : Icc Z z =ᵐ[nu a] chart a Z ⁻¹' Icc (chart a Z z) 1 := by
    filter_upwards [Levy.ae_pos a] with t ht
    rw [mem_Icc,mem_preimage,mem_Icc]
    have h₁ : chart a Z t ≤ 1 ↔ Z ≤ t := by
      have h₀ : chart a Z Z = 1 := by rw [chart,div_self hZ.ne',one_rpow]
      rw [← not_lt,← h₀,Selection.chart_lt hp hZ hZ (Selection.chart_pos a hZ ht),
        Selection.quant_chart hp hZ ht,not_lt]
    have h₂ : chart a Z z ≤ chart a Z t ↔ t ≤ z := by
      rw [← not_lt,Selection.chart_lt hp hZ ht hc,Selection.quant_chart hp hZ hz,not_lt]
    rw [h₁,h₂,and_comm]
  change nu a (Icc Z z) = _
  rw [measure_congr he,← Measure.map_apply (Selection.mchart _ _) measurableSet_Icc,
    Selection.chart_map ha hZ,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (show Icc (chart a Z z) 1 ⊆ Ioi (0:ℝ) from fun _ h => hc.trans_le h.1),
    Real.volume_Icc]

end Marks

end Manuscript

#print axioms Manuscript.Marks.levy_segment

