import checks.MomentForecast

noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
open Mix (grid grid_pos grid_le grid_anti grid_succ grid_zero grid_ratio)
variable {a d s t r ξ c C L δ k R x m₀ : ℝ} {f g : ℝ → ℝ} {μ η : State}
variable {J i j : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {A : Set Ω}
  {H : Twin N μ η X Y u v} {F : ℝ → ℝ≥0∞}

def scaleDeviation (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (ξ : ℝ) (J i : ℕ)
    (w : Ω) := (grid (i+1))⁻¹ * deviation Q ℱ X Y ξ (epoch J (i+1)) w

lemma m_deviation (Q : Measure Ω) (ℱ : Filtration ℝ m) (X Y : Path Ω) (ξ t : ℝ) :
    Measurable[ℱ t] (deviation Q ℱ X Y ξ t) :=
  stronglyMeasurable_condExp.measurable

namespace PinnedLaw
variable [IsProbabilityMeasure Q] (B : PinnedLaw Q ℱ X Y ξ)
include B


lemma cross2 (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (∫ w, deviation Q ℱ X Y ξ s w * deviation Q ℱ X Y ξ t w ∂Q) =
      ∫ w, deviation Q ℱ X Y ξ s w ^ 2 ∂Q := by
  let Z := deviation Q ℱ X Y ξ
  have hi := (B.lp ⟨hs,hst.trans ht⟩).1
  have hj := (B.lp ⟨hs.trans hst,ht⟩).1
  have he := condExp_mul_of_stronglyMeasurable_left
    (m_deviation Q ℱ X Y ξ s).stronglyMeasurable (hi.integrable_mul hj)
    (hj.integrable (by norm_num))
  change (∫ w, (Z s * Z t) w ∂Q) = _
  rw [← integral_condExp (ℱ.le s),integral_congr_ae he]
  apply integral_congr_ae
  filter_upwards [B.forecast hs hst ht] with w hw
  rw [Pi.mul_apply,hw,sq]

/-- Centered, normalized quadratic moments have dyadically decaying
covariances. The estimate includes the last scale where the age is zero. -/
lemma array (J : ℕ) : Fluct Q (scaleDeviation Q ℱ X Y ξ J) J 3 (1/2) := by
  refine ⟨fun i hi => (B.lp (epoch_mem (show i+1 ≤ J from hi))).1.const_mul _,
    by norm_num,by constructor <;> norm_num,?_⟩
  intro i j hij hj
  have hi : i+1 ≤ J := Nat.lt_of_le_of_lt hij hj
  have hs : 0 ≤ epoch J (j+1) := epoch_nn hj
  have ht := (epoch_mem hi).2
  have hst := epoch_anti J (Nat.succ_le_succ hij)
  let Z := deviation Q ℱ X Y ξ
  have eq (w) : scaleDeviation Q ℱ X Y ξ J j w * scaleDeviation Q ℱ X Y ξ J i w =
      ((grid (j+1))⁻¹ * (grid (i+1))⁻¹) *
        (Z (epoch J (j+1)) w * Z (epoch J (i+1)) w) := by
    unfold scaleDeviation Z
    ring
  simp_rw [eq]
  unfold Z
  rw [integral_const_mul,B.cross2 hs hst ht]
  have hv := grid_pos (j+1)
  have hu := grid_pos (i+1)
  have hl : grid (j+1) / grid (i+1) = (1/2:ℝ)^(j-i) := by
    simpa using grid_ratio 1 hij
  apply (mul_le_mul_of_nonneg_left ((B.lp (epoch_mem (show j+1 ≤ J from hj))).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (epoch_le J _) 2) (by norm_num)))
    (show 0 ≤ (grid (j+1))⁻¹ * (grid (i+1))⁻¹ by positivity)).trans_eq
  rw [← hl]
  field_simp

end PinnedLaw

end StableHeat.Growth

#print axioms StableHeat.Growth.PinnedLaw.cross2
#print axioms StableHeat.Growth.PinnedLaw.array

