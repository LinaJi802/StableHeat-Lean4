import checks.BoxExpectation

noncomputable section
namespace StableHeat.Selection.Randomized
open Real Set MeasureTheory Filter Topology Heat SPDE Cloud Mix
open scoped ENNReal NNReal

variable {a L η d t c r ε x y z : ℝ} {μ ν : State} {J i n : ℕ} {H : Bounds}
  {U : Rule} {R : ℕ → ℝ} {C B : ℝ≥0}
open Joint Manuscript.Mesh
variable {T l : ℝ} {X Y : Lone T} {V : ℕ → Lone T} {φ : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {ℱ : Filtration ℝ m} {Z : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f : ℝ → ℝ} {M : ℕ → ℝ}

lemma expected_screen [IsProbabilityMeasure P] (h : Predictable ℱ u)
    (hm : Measurable (fun w : Ω × ℝ => Z w.2 w.1))
    (hs : Screened P a L η Z u H c) (J : ℕ) :
    ENNReal.ofReal (c * rarity a J) * ENNReal.ofReal (1/2) ≤
      ∫⁻ v in box, expectedPoint P H a L η J Z u v ∂spacetime := by
  rw [← box_mass,← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem box_meas] with v hv hb
  let A := {w | Pass H a L η J v.2 (Z v.1 w) (u v.1 w v.2)}
  have he : MeasurableSet A :=
    mpass _ _ _ _ _ measurable_const (hm.comp (measurable_id'.prodMk measurable_const))
      (h.sample v.1 v.2)
  have hl : c * rarity a J ≤ P.real A := hv (box_time hb) ((box_space hb).trans (by norm_num)) J
  refine (ENNReal.ofReal_le_ofReal hl).trans ?_
  rw [ofReal_measureReal,← lintegral_indicator_one he]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw]
    change (1:ℝ≥0∞) ≤ ENNReal.ofReal (bare H a L η J v.2 (Z v.1 w) (u v.1 w v.2))
    have hp : Pass H a L η J v.2 (Z v.1 w) (u v.1 w v.2) := hw
    rw [bare,taper_one hp,ENNReal.ofReal_one]
  rw [indicator_of_notMem hw]
  exact zero_le

theorem canonical_average (ha : a ∈ Ioo (1:ℝ) 2) (hc : 0 < c)
    (hs : Screened (Q a) a L η (canonicalRun ha μ).state (canonicalRun ha μ).field H c)
    (J : ℕ) :
    c * rarity a J * (1/2) ≤
      ∫ w, boxAverage H a L η J (pack 2 (panel (canonicalRun ha μ).field w)) ∂Q a := by
  let R := canonicalRun ha μ
  have h := R.solution
  apply (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ => (boxAverage_range ..).1)).mp
  rw [ENNReal.ofReal_mul (mul_pos hc (rarity_pos ..)).le,box_expectation h.predictable
    h.nonneg R.state_joint h.represents (R.field_int 2)]
  exact expected_screen h.predictable R.state_joint hs J

end StableHeat.Selection.Randomized

#print axioms StableHeat.Selection.Randomized.expected_screen
#print axioms StableHeat.Selection.Randomized.canonical_average

