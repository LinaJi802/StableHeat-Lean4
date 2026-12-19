import checks.CellWindow

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s r t T x y v B C L : ℝ} {N : Noise a P ℱ} {f : StableHeat.Mark → ℝ}
  {F G H : Poisson.Field Ω} {X U V W Y Z : Ω → ℝ} {A D : Set Ω} {b : Prop}
  {I : ℝ → Ω → ℝ}
open Counting
variable {p : StableHeat.Mark} {k : ℕ → ℕ} {n : ℕ} {c d : ℝ}
  {E : ℕ → ℝ} {φ : ℝ → ℝ} {j : ℤ × ℤ} {l : ℕ}
variable [IsProbabilityMeasure P]

def cellWeight (l : ℕ) (j : ℤ × ℤ) (φ : ℝ → ℝ) : SPDE.Density Ω :=
  fun t _ x => spatialCell l j φ (t,x)

lemma cellWeight_pred (ℱ : Filtration ℝ m) (l j) (hφ : Measurable φ) :
    SPDE.Predictable ℱ (cellWeight l j φ) := by
  let _ := SPDE.pred ℱ
  have he : Measurable (spatialCell l j φ) :=
    (hφ.comp measurable_snd).indicator (cell_meas _ _)
  exact he.comp (((Cut.pred_time ℱ).comp measurable_fst).prodMk measurable_snd)

lemma cell_integral_bound (ha : 0 < a) (hb : ∀ y, |φ y| ≤ c) (l j T) :
    (∫⁻ z, ENNReal.ofReal (|spatialCell l j φ z|^a) ∂Joint.strip T) ≤
      ENNReal.ofReal (c^a) * volume (cell (step l) j) := by
  have he := lintegral_mono' (f := fun z => ENNReal.ofReal (|spatialCell l j φ z|^a))
    (strip_le T) le_rfl
  rw [← setLIntegral_const,← lintegral_indicator (cell_meas _ _)]
  refine he.trans (lintegral_mono fun z => ?_)
  by_cases hz : z ∈ cell (step l) j
  · rw [spatialCell,indicator_of_mem hz,indicator_of_mem hz]
    exact ENNReal.ofReal_le_ofReal (rpow_le_rpow (abs_nonneg _) (hb _) ha.le)
  rw [spatialCell,indicator_of_notMem hz,indicator_of_notMem hz,abs_zero,zero_rpow ha.ne',
    ENNReal.ofReal_zero]

lemma cell_power (_N : Noise a P ℱ) (ha : 0 < a) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ c) (l j T) :
    inputPower P a T (cellWeight l j φ) < ∞ := by
  rw [power_on_strip P _ _ (cellWeight_pred ℱ l j hφ)]
  have he := cell_integral_bound ha hb l j T
  have hm := lintegral_mono (μ := P) (fun _ : Ω => he)
  refine hm.trans_lt ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (cell_finite _ _)

theorem cell_process (N : Noise a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ c) (l j) (hT : 0 ≤ T) :
    ∃ I, IntegralOn N (fun _ => oneCell l j φ) T I := by
  have hp := cellWeight_pred ℱ l j hφ
  change ∃ I, IntegralOn N (linearField (cellWeight l j φ)) T I
  have he := cell_power N (zero_lt_one.trans ha.1) hφ hb l j T
  exact controlled_process N ha hT hp he (linearField_known hp)
    (self_control P a T (cellWeight l j φ))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.cellWeight_pred
#print axioms Manuscript.Mesh.cell_integral_bound
#print axioms Manuscript.Mesh.cell_power
#print axioms Manuscript.Mesh.cell_process

