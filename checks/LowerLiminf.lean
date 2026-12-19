import checks.PaidValue

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! Formula (4.17) along any net of scales approaching zero. In
particular take r = id with the right filter at 0, or take any
positive sequence r n → 0 with l = atTop. Then ℓ = log (1/r) → ∞. -/
universe υ
variable {B K ρ σ : ℝ}

lemma liminf_bound {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ}
    (h : ∀ᶠ i in l, x ≤ f i ∧ f i ≤ 1) : x ≤ liminf f l :=
  le_liminf_of_le
    (isBoundedUnder_of_eventually_le (h.mono fun _ hi => hi.2)).isCoboundedUnder_ge
    (h.mono fun _ hi => hi.1)

theorem glower (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hδ : 0 < δ)
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∃ κ > 0, ∀ᶠ b in atTop,
      ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ}
        (_hzero : Tendsto r l (𝓝[>] (0:ℝ))) (f : ι → ℝ),
        (∀ᶠ i in l, PaidValue.{υ} a d C ρ δ b M R L (r i) (f i)) →
          κ * (b^(-(8/9:ℝ)) * (log b)^(-(p a*(8/9)))) ≤ liminf f l := by
  dsimp only
  obtain ⟨κ,hκ,h⟩ := paid_uniform.{υ} ha hp hδ hd hc ht hr R L
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h] with b hb
  intro ι l _ r hzero f hf
  exact liminf_bound (((hzero.eventually hb).and hf).mono fun _ h => h.1 _ h.2)

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.liminf_bound
#print axioms StableHeat.Growth.Sampling.glower

