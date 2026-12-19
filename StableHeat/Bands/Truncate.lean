import StableHeat.Bands.Iteration
import StableHeat.Density.VerySmall

/-! Upper and lower truncations, with explicit values at zero. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Ω → ℝ} {b d C : ℝ}

def low (d b x : ℝ) := if x ∈ Ioc 0 b then x^d else 0
def high (d b x : ℝ) := if b < x then x^d else 0
def band (f : Ω → ℝ) (b : ℝ) := {ω | f ω ∈ Ioc (b/2) b}

lemma low_nn (d b x) : 0 ≤ low d b x := by
  unfold low; split
  · exact rpow_nonneg (le_of_lt (by assumption : x ∈ Ioc 0 b).1) _
  · exact le_rfl
lemma high_nn (hb : 0 ≤ b) (d x) : 0 ≤ high d b x := by
  unfold high; split
  · exact rpow_nonneg (hb.trans (le_of_lt (by assumption))) _
  · exact le_rfl

lemma low_eq (hd : 0 < d) {x} (hx : 0 ≤ x) (hl : x ≤ b) : low d b x = x^d := by
  rcases hx.eq_or_lt with rfl|hp
  · simp [low,Real.zero_rpow hd.ne']
  · exact ite_eq_left ⟨hp,hl⟩

lemma low_le (hd : 0 ≤ d) (hb : 0 ≤ b) (x) : low d b x ≤ b^d := by
  unfold low; split
  next h => exact rpow_le_rpow h.1.le h.2 hd
  next => exact rpow_nonneg hb _
lemma high_le (hd : d ≤ 0) (hb : 0 < b) (x) : high d b x ≤ b^d := by
  unfold high; split
  next h => exact rpow_le_rpow_of_nonpos hb h.le hd
  next => exact rpow_nonneg hb.le _

lemma band_meas (hf : Measurable f) (b) : MeasurableSet (band f b) := hf measurableSet_Ioc
lemma low_meas (hf : Measurable f) (d b) : Measurable (fun ω => low d b (f ω)) :=
  Measurable.ite (hf measurableSet_Ioc) (hf.pow_const _) measurable_const
lemma high_meas (hf : Measurable f) (d b) : Measurable (fun ω => high d b (f ω)) :=
  Measurable.ite (measurableSet_lt measurable_const hf) (hf.pow_const _) measurable_const

lemma low_int (hf : Measurable f) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    Integrable (fun ω => low d b (f ω)) μ :=
  Integrable.of_bound (low_meas hf _ _).aestronglyMeasurable (b^d) (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (low_nn _ _ _)]; exact low_le hd hb _)

lemma high_int (hf : Measurable f) (hd : d ≤ 0) (hb : 0 < b) :
    Integrable (fun ω => high d b (f ω)) μ :=
  Integrable.of_bound (high_meas hf _ _).aestronglyMeasurable (b^d) (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (high_nn hb.le _ _)]; exact high_le hd hb _)

lemma by_band {g k : Ω → ℝ} (hf : Measurable f) (hg : Integrable g μ) (hk : Integrable k μ)
    (h : ∀ w, g w ≤ k w + (band f b).indicator (fun _ => C) w) :
    (∫ w, g w ∂μ) ≤ (∫ w, k w ∂μ) + μ.real (band f b) * C := by
  have hi := (integrable_const (μ := μ) C).indicator (band_meas hf b)
  refine (integral_mono hg (hk.add hi) h).trans_eq ?_
  rw [integral_add' hk hi,integral_indicator (band_meas hf _),setIntegral_const,smul_eq_mul]

lemma low_step (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Measurable f) (hd : 0 < d) (hb : 0 < b) :
    (∫ w, low d b (f w) ∂μ) ≤
      (∫ w, low d (b/2) (f w) ∂μ) + μ.real (band f b)*b^d := by
  apply by_band hf (low_int hf hd.le hb.le) (low_int hf hd.le (by positivity))
  intro w
  by_cases hw : w ∈ band f b
  · rw [indicator_of_mem hw]
    exact (low_le hd.le hb.le _).trans (le_add_of_nonneg_left (low_nn _ _ _))
  rw [indicator_of_notMem hw,add_zero]
  by_cases hu : f w ∈ Ioc 0 b
  · have hk : f w ≤ b/2 := le_of_not_gt fun hh => hw ⟨hh,hu.2⟩
    rw [low_eq hd hu.1.le hu.2,low_eq hd hu.1.le hk]
  · rw [low,ite_eq_right hu]; exact low_nn _ _ _

lemma high_step (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Measurable f) (hd : d < 0) (hb : 0 < b) :
    (∫ w, high d b (f w) ∂μ) ≤
      (∫ w, high d (2*b) (f w) ∂μ) + μ.real (band f (2*b))*b^d := by
  apply by_band hf (high_int hf hd.le hb) (high_int hf hd.le (by positivity))
  intro w
  by_cases hw : w ∈ band f (2*b)
  · rw [indicator_of_mem hw]
    exact (high_le hd.le hb _).trans (le_add_of_nonneg_left (high_nn (by positivity) _ _))
  rw [indicator_of_notMem hw,add_zero]
  by_cases hu : b < f w
  · have hk : 2*b < f w := lt_of_not_ge fun hh => hw ⟨by simpa using hu,hh⟩
    simp only [high,ite_eq_left hu,ite_eq_left hk,le_refl]
  · rw [high,ite_eq_right hu]; exact high_nn (by positivity) _ _

end StableHeat.Bands
