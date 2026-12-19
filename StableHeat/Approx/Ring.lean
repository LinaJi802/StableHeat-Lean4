import StableHeat.Approx.Gates

/-! L¹ approximation by real linear combinations of indicators
from a generating ring. -/
noncomputable section
namespace StableHeat
open Set MeasureTheory Filter Topology
open scoped symmDiff ENNReal
variable {S : Type*} [m : MeasurableSpace S] {μ : Measure S} {C : Set (Set S)}
  {f g h k : S → ℝ} {ε : ℝ≥0∞}

def dev (μ : Measure S) (f g : S → ℝ) := ∫⁻ x, ‖f x - g x‖ₑ ∂μ

lemma dev_tri (μ : Measure S) (hf : Measurable f) (hg : Measurable g) (h : S → ℝ) :
    dev μ f h ≤ dev μ f g + dev μ g h := by
  unfold dev
  rw [← lintegral_add_left (show Measurable (fun x => ‖f x-g x‖ₑ) from (hf.sub hg).eNorm)]
  refine lintegral_mono fun x => ?_
  simpa using eNorm_add_le (f x - g x) (g x - h x)

lemma dev_add (μ : Measure S) (hf : Measurable f) (hg : Measurable g) (h k : S → ℝ) :
    dev μ (f + h) (g + k) ≤ dev μ f g + dev μ h k := by
  unfold dev
  rw [← lintegral_add_left (show Measurable (fun x => ‖f x-g x‖ₑ) from (hf.sub hg).eNorm)]
  refine lintegral_mono fun x => ?_
  simp only [Pi.add_apply,show f x + h x - (g x+k x) = f x-g x+(h x-k x) by ring]
  exact eNorm_add_le _ _

inductive Lin (C : Set (Set S)) : (S → ℝ) → Prop
  | cell (c : ℝ) {A : Set S} : A ∈ C → Lin C (A.indicator fun _ => c)
  | add {f g : S → ℝ} : Lin C f → Lin C g → Lin C (f+g)

lemma Lin.meas (h : Lin C f) (hC : m = MeasurableSpace.generateFrom C) : Measurable f := by
  induction h with
  | cell c h =>
    exact measurable_const.indicator (by rw [hC]; exact MeasurableSpace.measurableSet_generateFrom h)
  | add _ _ ih ik => exact ih.add ik

variable [IsFiniteMeasure μ]

lemma dense_simple (h : IsSetRing C) (hu : univ ∈ C) (hC : m = MeasurableSpace.generateFrom C)
    (f : SimpleFunc S ℝ) (he : 0 < ε) : ∃ g, Lin C g ∧ dev μ f g < ε := by
  classical
  induction f using SimpleFunc.induction generalizing ε with
  | @const c A hA =>
    have ha : ∃ D : Set (Set S), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
      ⟨{univ},countable_singleton _,singleton_subset_iff.mpr hu,by simp⟩
    have hz : ‖c‖ₑ + 1 ≠ ∞ := by finiteness
    obtain ⟨B,hB,hb⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      h ha hC hA (ENNReal.div_pos he.ne' hz)
    refine ⟨_,.cell c hB,?_⟩
    have hm : MeasurableSet B := by rw [hC]; exact MeasurableSpace.measurableSet_generateFrom hB
    have hv := (ENNReal.lt_div_iff_mul_lt (Or.inl (by positivity)) (Or.inl hz)).mp hb
    rw [mul_comm,← lintegral_indicator_const (hm.symmDiff hA)] at hv
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hv
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;>
      simp [SimpleFunc.piecewise_apply,hx,hy,mem_symmDiff]
  | @add f k _ ih ik =>
    obtain ⟨u,hu',hh⟩ := ih (ENNReal.half_pos he.ne')
    obtain ⟨v,hv',hk⟩ := ik (ENNReal.half_pos he.ne')
    exact ⟨_,.add hu' hv',lt_of_le_of_lt (dev_add μ f.measurable (hu'.meas hC) k v)
      ((ENNReal.add_lt_add hh hk).trans_eq (ENNReal.add_halves _))⟩

theorem dense_ring (h : IsSetRing C) (hu : univ ∈ C) (hC : m = MeasurableSpace.generateFrom C)
    (hm : Measurable f) (hi : Integrable f μ) (he : 0 < ε) :
    ∃ g, Lin C g ∧ dev μ f g < ε := by
  obtain ⟨u,h₁,_⟩ := (memLp_one_iff_integrable.mpr hi).exists_simpleFunc_eLpNorm_sub_lt
    (by simp) (ENNReal.half_pos he.ne').ne'
  rw [eLpNorm_one_eq_lintegral_eNorm (hm.sub u.measurable).aestronglyMeasurable] at h₁
  obtain ⟨v,hv,h₂⟩ := dense_simple (μ := μ) h hu hC u (ENNReal.half_pos he.ne')
  exact ⟨v,hv,lt_of_le_of_lt (dev_tri μ hm u.measurable v)
    ((ENNReal.add_lt_add h₁ h₂).trans_eq (ENNReal.add_halves _))⟩
end StableHeat
