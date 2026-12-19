import StableHeat.Paper.Equation

/-! The càdlàg integral version is unique off one null set for each test function. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r C : ℝ} {X Y : Path Ω} {u v : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ}
variable [IsProbabilityMeasure P] {I J : ℝ → Ω → ℝ}

lemma IntegralProcess.unique (h : IntegralProcess N u f I) (k : IntegralProcess N u f J) :
    ∀ᵐ w ∂P, ∀ t ≥ 0, I t w = J t w := by
  have he (q : ℚ) : ∀ᵐ w ∂P, I (max q 0) w = J (max q 0) w :=
    (h.2 _ (le_max_right (q:ℝ) 0)).unique (k.2 _ (le_max_right _ _)) (le_max_right _ _)
  filter_upwards [h.1,k.1,ae_all_iff.mpr he] with w hi hj hw
  intro t ht
  by_contra hn
  have h₀ : I (max t 0) w - J (max t 0) w ≠ 0 := by
    rw [max_eq_left ht]; exact sub_ne_zero.mpr hn
  have hh : ∀ᶠ r in 𝓝[>] t, I (max r 0) w - J (max r 0) w ≠ 0 :=
    ((hi.isRightContinuous t).sub (hj.isRightContinuous t)).tendsto.eventually
      (eventually_ne_nhds h₀)
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hh
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < b from hb)
  exact hs (show (q:ℝ) ∈ Ioc t b from ⟨hq,hq'.le⟩) (sub_eq_zero.mpr (hw q))

lemma WeakSolution.equation_for (h : WeakSolution N μ X u) (hf : Test f)
    (hi : IntegralProcess N u f I) : ∀ᵐ w ∂P, ∀ t ≥ 0,
      eval (X t w) f = eval μ f + drift X f w 0 t + I t w := by
  obtain ⟨J,hj,he⟩ := h.equation f hf
  filter_upwards [hj.unique hi,he] with w hu hw
  intro t ht
  rw [← hu t ht]
  exact hw t ht

end StableHeat.Paper

