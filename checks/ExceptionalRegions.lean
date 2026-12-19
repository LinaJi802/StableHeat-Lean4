import checks.StrictEnergy
import checks.ProfileCostBound
import checks.ComparisonCosts
import checks.MinorBranches

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}

lemma bothF_nonnegative (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g) :
    0 ≤ bothF a f g := by
  have hu (y) : 0 ≤ F a y := (mul_pos (lowerF_pos ha) (K1_pos y)).le.trans (F_lower_direct ha y)
  exact add_nonneg (hf.pair_nn hu) (hg.pair_nn hu)

lemma small_average (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g)
    (hm : minor f g ≤ b) :
    Wj a f g ≤ 4*Both.cap a*b^Both.exponent a*Both.sum f g^Both.exponent a := by
  have hd := (exponent_pos ha).le
  have hp := cap_pos a
  have h₀ := min_nn hf hg
  have hb := h₀.trans hm
  refine (minor_wj ha hf hg).trans ?_
  rw [split_power ha h₀,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow h₀ hm hd) (by positivity))
    (rpow_le_rpow h₀ (Both.min_le hf hg) hd) (by positivity) (by positivity)

lemma large_pairing (ha : a ∈ Ioo (1:ℝ) 2) (hf : Slice f) (hg : Slice g)
    (hk : Both.sum f g ≤ k) (hb : 0 < b) (hu : b⁻¹ ≤ bothF a f g) :
    Wj a f g ≤ 4*Both.cap a*k^(2-a)*b*bothF a f g := by
  have hp := cap_pos a
  have hn := (sum_nn hf hg).trans hk
  refine (minor_wj ha hf hg).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (min_nn hf hg) ((Both.min_le hf hg).trans hk) (sub_nonneg.mpr ha.2.le))
    (by positivity)).trans ?_)
  rw [mul_assoc _ b,mul_comm b]
  exact le_mul_of_one_le_right (by positivity) ((inv_le_iff_one_le_mul₀ hb).mp hu)

lemma choose_level (ha : a ∈ Ioo (1:ℝ) 2) (hk : 0 < k) (hξ : 0 < ξ) :
    ∃ b ∈ Ioo (0:ℝ) 1, 4*Both.cap a*b^Both.exponent a ≤ ξ ∧
      4*Both.cap a*k^(2-a)*b ≤ ξ := by
  have hd := exponent_pos ha
  have hc := cap_pos a
  let r := (ξ/(4*Both.cap a))^(1/Both.exponent a)
  let t := ξ/(4*Both.cap a*k^(2-a))
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 < t := by unfold t; positivity
  let b := min (1/2:ℝ) (min r t)
  have hb : 0 < b := by unfold b; positivity
  have hk₁ : b ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hk₂ : b ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b,⟨hb,(min_le_left _ _).trans_lt (by norm_num)⟩,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hb.le hk₁ hd.le)
      (by positivity : 0 ≤ 4*Both.cap a)).trans_eq ?_
    unfold r
    rw [← rpow_mul (by positivity),div_mul_cancel₀ _ hd.ne',rpow_one,
      mul_div_cancel₀ _ (by positivity)]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hk₂

end Details

end Manuscript

#print axioms Manuscript.Details.bothF_nonnegative
#print axioms Manuscript.Details.small_average
#print axioms Manuscript.Details.large_pairing
#print axioms Manuscript.Details.choose_level

