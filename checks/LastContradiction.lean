import checks.RetainedValue

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! End of Step 5, keeping the order of the two limits. The final
exclusion of small scales is obtained directly from the numerical
floor and ceiling, independently of the main proof of Lemma 4.1. -/
universe υ
variable {B K ρ σ : ℝ}

theorem retained_liminf (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : 0 < δ)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∃ κ > 0, ∀ᶠ b in atTop,
      ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ}
        (_hzero : Tendsto r l (𝓝[>] (0:ℝ))) (f : ι → ℝ),
        (∀ᶠ i in l, RetainedValue.{υ} a d C K ρ δ b M R L (r i) (f i)) →
          κ * smallFactor a b ≤ liminf f l := by
  dsimp only
  obtain ⟨κ,hκ,h⟩ := retained_uniform.{υ} ha hp hδ hd hc ht hr R L
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h] with b hb
  intro ι l _ r hzero f hf
  apply liminf_bound
  filter_upwards [hzero.eventually hb,hf] with i hu hi
  exact ⟨(hu _ hi).1,(hu _ hi).2.1⟩

lemma final_excess (ha : a ∈ Ioo (1:ℝ) 2) (hd : 8/9 < (1-8*δ)/p a) (hc : 0 < c) :
    ∀ᶠ b in atTop, ∀ y, c * smallFactor a b ≤ y →
      20 < costConstant a * costScale a δ b * y := by
  have hh := (cost_diverges hd).const_mul_atTop (mul_pos (cost_pos ha) hc)
  filter_upwards [hh.eventually (eventually_gt_atTop 20),eventually_gt_atTop (1:ℝ)] with b h hb
  intro y hy
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hy
    (mul_pos (cost_pos ha) (costScale_pos hb _ _)).le)
  exact lt_of_lt_of_eq h (by ring)

theorem no_small_scales (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : 0 < δ)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ)
    (hgap : 8/9 < (1-8*δ)/p a) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∀ᶠ b in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ y, ¬RetainedValue.{υ} a d C K ρ δ b M R L h y := by
  dsimp only
  obtain ⟨κ,hκ,h⟩ := retained_uniform.{υ} ha hp hδ hd hc ht hr R L
  filter_upwards [h,final_excess ha hgap hκ] with b hb he
  filter_upwards [hb] with t ht
  intro y hy
  obtain ⟨h₁,_,h₂⟩ := ht y hy
  exact (he y h₁).not_ge h₂

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.retained_liminf
#print axioms StableHeat.Growth.Sampling.final_excess
#print axioms StableHeat.Growth.Sampling.no_small_scales

