import StableHeat.Climb.Grid

/-!
# Lemma 4.2 (v:multi)

The excess may be centered at any deterministic point. The argument uses only the
lower mass restriction, so the constant works for every upper mass restriction.
-/
noncomputable section
namespace StableHeat.Growth
open Real Set MeasureTheory Filter Topology SPDE Poisson
open Mix (grid ledger)
universe w

theorem multi {a β : ℝ} (ha : a ∈ Ioo (1:ℝ) 2) (hp : p a < 10/9) (hβ : p a < β) :
    ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ), ∀ C ≥ 0, ∀ c > 0, ∃ z > 0,
      ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ η : State} {X Y : Path Ω} {u v : Density Ω}
        {J : ℕ} {ξ m₀ : ℝ} {H : Twin N μ η X Y u v},
        Share H m₀ → Pin μ η m₀ ξ → c*grid J^p a ≤ m₀ →
        (∀ n ≤ J, ledger a L ξ n η ≤ k*n+C) →
        IsProbabilityMeasure (shifted P X Y m₀) ∧
        9/10 ≤ (shifted P X Y m₀).real
          {ω | ∀ t ∈ Icc (0:ℝ) (1-grid J), 2*z*(grid J+t)^β ≤ capital X Y t ω} := by
  obtain ⟨β',hb,hb'⟩ := exists_between hβ
  have hp' := (zero_lt_one.trans (one_lt_p ha)).trans hb
  filter_upwards [grid_gain.{w} ha hp hb] with k hk
  filter_upwards [hk] with L hl
  intro C hC c hc
  obtain ⟨z,hz,h⟩ := hl C hC c hc
  refine ⟨safe β' β z/2,half_pos (safe_pos hb' hz),?_⟩
  intro Ω m P hP ℱ N μ η X Y u v J ξ m₀ H q₀ hx hi hs
  let _ := q₀.prob
  have ht := q₀.backed.interpolate hp' hb' hz (h q₀ hx hi hs)
  rw [show 2*(safe β' β z/2) = safe β' β z by ring]
  exact ⟨q₀.prob,le_trans (by norm_num) ht.lower⟩

end StableHeat.Growth
