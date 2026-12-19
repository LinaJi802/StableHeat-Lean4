import checks.MomentArray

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

def radiusRatio (X Y : Path Ω) (ξ : ℝ) (J j : ℕ) (w : Ω) :=
  (grid j)⁻¹ * moment2 X Y ξ (epoch J j) w

omit m in
lemma radius_nonneg (X Y : Path Ω) (ξ : ℝ) (J j : ℕ) (w : Ω) :
    0 ≤ radiusRatio X Y ξ J j w :=
  mul_nonneg (inv_nonneg.mpr (grid_pos _).le) ENNReal.toReal_nonneg

def radiusAllowance := prefixAllowance (scatter 3 (1/2)) 1 (1/50)

lemma radiusAllowance_nonneg : 0 ≤ radiusAllowance := prefix_nn _ one_pos (by norm_num)

namespace PinnedLaw
variable [IsProbabilityMeasure Q] (B : PinnedLaw Q ℱ X Y ξ)
include B


theorem radius_prefix (J : ℕ) :
    Likely Q (1/50) (fun w => ∀ k ≤ J,
      ∑ i ∈ Finset.range k, radiusRatio X Y ξ J (i+1) w ≤ 2*k + radiusAllowance) := by
  let D := scaleDeviation Q ℱ X Y ξ J
  have hm (i : ℕ) (_ : i < J) : Measurable (D i) :=
    ((m_deviation Q ℱ X Y ξ _).mono (ℱ.le _) le_rfl).const_mul _
  have hl := (B.array J).likely hm one_pos (by norm_num : (0:ℝ) < 1/50)
  have he : ∀ᵐ w ∂Q, ∀ i < J, radiusRatio X Y ξ J (i+1) w ≤ D i w + 1 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ?_
    filter_upwards [B.deviation_eq (epoch_mem (show i+1 ≤ J from hi))] with w hw
    unfold radiusRatio D scaleDeviation
    rw [hw,mul_sub]
    have h := (inv_mul_le_iff₀ (grid_pos (i+1))).mpr
      ((epoch_le J (i+1)).trans_eq (mul_one _).symm)
    linarith only [h]
  apply hl.lift
  filter_upwards [he] with w hw hg k hk
  refine (Finset.sum_le_sum (s := Finset.range k)
    (fun i h => hw i ((Finset.mem_range.mp h).trans_le hk))).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  have h := hg.one radiusAllowance_nonneg hk
  change (∑ i ∈ Finset.range k, D i w) ≤ 1*k+radiusAllowance at h
  linarith only [h]

end PinnedLaw

end StableHeat.Growth

#print axioms StableHeat.Growth.PinnedLaw.radius_prefix

