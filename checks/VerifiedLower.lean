import checks.PathAverages

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

/-- The double limit of (4.17) followed by the retained-mass estimate.
The scale, initial data, noise and coupling may all vary along the filter.
No hypothesis on a change of measure or on an expected increment is needed. -/
theorem glower_verified (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9)
    (hδ : δ ∈ Ioo (0:ℝ) (1/4))
    (hd : Roof a D) (hc : Envelope a ε) (ht : Tests a d c B C K)
    (hr : WeightBounds a δ ρ σ) (R L : ℝ) :
    let M := cutoffSize (averageConstant a R D d c B C K)
    ∃ κ > 0, ∃ κ' > 0, ∀ᶠ b in atTop,
      ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {r : ι → ℝ}
        (_hzero : Tendsto r l (𝓝[>] (0:ℝ))) (f g : ι → ℝ),
        (∀ᶠ i in l, PathAverages.{υ} a d C δ b M R L (r i) (f i) (g i)) →
          κ * (b^(-(8/9:ℝ)) * (log b)^(-(p a*(8/9)))) ≤ liminf f l ∧
          κ' * (b^(-(8/9:ℝ)) * (log b)^(-(p a*(8/9)))) ≤ liminf g l := by
  dsimp only
  obtain ⟨κ,hκ,h⟩ := glower.{υ} ha hp hδ.1 hd hc ht hr R L
  obtain ⟨κ',hκ',h'⟩ := retained_liminf.{υ} ha hp hδ.1 hd hc ht hr R L
  refine ⟨κ,hκ,κ',hκ',?_⟩
  filter_upwards [h,h',eventually_gt_atTop (exp 1)] with b hf hg hb
  intro ι l _ r hzero f g hi
  have hm := ((hi.and (hzero.eventually (wide_eventually ha hp))).and
    (hzero.eventually (gsmall ha))).mono fun _ h =>
      h.1.1.identified hd ht hδ hb hr h.1.2 h.2.1
  exact ⟨hf hzero f (hm.mono fun _ h => h.1),hg hzero g (hm.mono fun _ h => h.2)⟩

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.glower_verified

