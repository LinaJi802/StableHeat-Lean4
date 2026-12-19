import checks.DustIntegral

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)
variable {δ : ℝ}

def tierIntegral (a δ B : ℝ) :=
  B⁻¹ * (∫ ξ in Ioc δ B, ξ^(1+Qr a-a)) + ∫ ξ in Ioi B, ξ^(Qr a-a)

def tierConstant (a : ℝ) := 1/sourceExp a + 1/(-tailExp a)

lemma tier_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < tierConstant a := by
  have h₁ := source_pos ha
  have h₂ := neg_pos.mpr (tail_neg ha)
  unfold tierConstant
  positivity

lemma tier_exact (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hl : δ ≤ B) :
    tierIntegral a δ B =
      B⁻¹ * ((B^sourceExp a-δ^sourceExp a) / sourceExp a) + B^tailExp a/(-tailExp a) := by
  have hp := source_pos ha
  have hn := tail_neg ha
  unfold sourceExp at hp
  unfold tailExp at hn
  rw [tierIntegral,← intervalIntegral.integral_of_le hl,integral_rpow (Or.inl (by linarith)),
    integral_Ioi_rpow_of_lt (by linarith) (hd.trans_le hl),
    show 1+Qr a-a+1 = sourceExp a by unfold sourceExp; ring,
    show Qr a-a+1 = tailExp a by unfold tailExp; ring,div_neg,neg_div]

theorem tier_bound (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < δ) (hl : δ ≤ B) :
    tierIntegral a δ B ≤ tierConstant a*B^tailExp a := by
  have hB := hd.trans_le hl
  have hp := source_pos ha
  rw [tier_exact ha hd hl,tierConstant,add_mul]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (sub_le_self _ (rpow_nonneg hd.le _)) hp.le)
      (inv_nonneg.mpr hB.le)).trans_eq ?_
    have he : B^sourceExp a = B^tailExp a*B := by
      rw [← rpow_add_one hB.ne',show sourceExp a = tailExp a+1 by unfold sourceExp tailExp; ring]
    rw [he]
    field_simp
  exact le_of_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.tier_pos
#print axioms Manuscript.Details.tier_exact
#print axioms Manuscript.Details.tier_bound
