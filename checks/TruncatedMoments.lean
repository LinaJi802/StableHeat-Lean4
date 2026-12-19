import StableHeat.Bands.Bounds

noncomputable section
namespace StableHeat.Bands
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE
variable {a h s τ b c C Q d : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
    {X Y : Path Ω} {u v : Density Ω} {μ : State}
variable (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ)
include hx hy ha hτ

/-- Both integrals in (2.24), with their original truncation sets.
The upper-tail constant works for all choices of the lower-tail exponent. -/
theorem truncated_moments :
    ∃ C > 0, ∀ d > (0:ℝ), ∃ D > 0, ∀ s ≥ τ, ∀ h > 0, ∀ b ≥ h^γ a, ∀ x,
      let A := amount X Y s h x
      IntegrableOn (fun w => A w ^ d) {w | A w ≤ b} P ∧
      IntegrableOn (fun w => A w ^ (1-a)) {w | b < A w} P ∧
      (∫ w in {w | A w ≤ b}, A w ^ d ∂P) ≤ D*b^(d+q a (Lambda a)) ∧
      (∫ w in {w | b < A w}, A w ^ (1-a) ∂P) ≤ C*b^(1+q a (Lambda a)-a) := by
  obtain ⟨C,hC,hu⟩ := upper_moment hx hy ha hτ
  refine ⟨C,hC,fun d hd => ?_⟩
  obtain ⟨D,hD,hl⟩ := lower_moment hx hy ha hτ hd
  refine ⟨D,hD,fun s hs h hh b hb x => ?_⟩
  let A := amount X Y s h x
  have hm : Measurable A :=
    (heat_meas hx (hτ.le.trans hs) hh x).add (heat_meas hy (hτ.le.trans hs) hh x)
  have hp : 0 < b := (rpow_pos_of_pos hh _).trans_le hb
  have h₀ := measurableSet_le hm (measurable_const (a := b))
  have h₁ := measurableSet_lt (measurable_const (a := b)) hm
  have hf : {w | A w ≤ b}.indicator (fun w => A w ^ d) = fun w => low d b (A w) := by
    funext w
    have hn : 0 ≤ A w := amount_nn X Y s hh x w
    rcases hn.eq_or_lt with he|he
    · simp [Set.indicator,low,← he,hp.le,zero_rpow hd.ne']
    simp [Set.indicator,low,he]
  have hg : {w | b < A w}.indicator (fun w => A w ^ (1-a)) =
      fun w => high (1-a) b (A w) := by
    funext w
    simp [Set.indicator,high]
  dsimp only
  rw [← integrable_indicator_iff h₀,← integrable_indicator_iff h₁,
    ← integral_indicator h₀,← integral_indicator h₁,hf,hg]
  exact ⟨low_int hm hd.le hp.le,high_int hm (sub_nonpos.mpr ha.1.le) hp,
    hl s hs h hh b hb x,hu s hs h hh b hb x⟩

end StableHeat.Bands

#print axioms StableHeat.Bands.truncated_moments

