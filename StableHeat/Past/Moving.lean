import StableHeat.Past.Temporal

/-! Dominated transport under restriction. -/
noncomputable section
namespace StableHeat.SPDE.Dynkin
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a B s t T : ℝ} {N : Noise a P ℱ}
  {φ ψ : ℝ → ℝ} {X Y : Path Ω} {μ η : State} {u v : Density Ω}
  {σ τ : ℕ → Ω → ℝ} {A : Set Ω}

lemma pass_on {A : Type*} [MeasurableSpace A] {M : Measure A}
    {x y : ℕ → A → ℝ} {f g : A → ℝ} {d : ℝ}
    {E : Set A} (hE : MeasurableSet E) (hi : ∀ n, Integrable (x n) (M.restrict E)) (hj : ∀ n, Integrable (y n) M)
    (hg : Integrable g M)
    (hx : ∀ᵐ w ∂M, Tendsto (fun n => x n w) atTop (𝓝 (f w)))
    (hy : ∀ᵐ w ∂M, Tendsto (fun n => y n w) atTop (𝓝 (g w)))
    (hb : ∀ n, ∀ᵐ w ∂M, |x n w| ≤ y n w)
    (he : ∀ n, (∫ w, y n w ∂M) = ∫ w, g w ∂M)
    (hd : ∀ n, (∫ w, x n w ∂M.restrict E) = d) :
    Integrable f (M.restrict E) ∧ (∫ w, f w ∂M.restrict E) = d := by

  change IntegrableOn f E M ∧ _
  rw [← integrable_indicator_iff hE,← integral_indicator hE]
  have hp n := (integrable_indicator_iff hE).mpr (hi n)
  refine pass hp hj hg ?_ hy ?_ he (fun n => by rw [integral_indicator hE,hd])
  · filter_upwards [hx] with w hw
    by_cases hn : w ∈ E <;> simp [hn,hw]
  · intro n
    filter_upwards [hb n] with w hw
    by_cases hn : w ∈ E
    · simpa [hn] using hw
    · simpa [hn] using (abs_nonneg _).trans hw

variable {f g d e : Surface}

theorem moving_on (hA : MeasurableSet[ℱ s] A) (hx : Segment N μ X u t) (hy : Segment N η Y v t)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Curve T f d) (hg : Curve T g e)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    Identity (P.restrict A) X Y u v a s t f g (heatOp f d) (heatOp g e) := by
  obtain ⟨B,h₁⟩ := row hf
  obtain ⟨C,h₂⟩ := row hg
  let K := max B C
  have hp := h₁.mono (le_max_left _ C)
  have hq := h₂.mono (le_max_right B _)
  have hi (n) := mesh_on hA hx hy ha hp hq hs hst ht n
  have hc : clock (P.restrict A) s t = (clock P s t).restrict (A ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ _
  have ii n := (hi n).int
  have iv n := (hi n).value
  simp only [hc] at ii iv
  have hj := dom_mean hx hy ha hs hst K
  have hk := totals_int_segment hx hy hs
  have hh := pass_on ((ℱ.le s _ hA).prod MeasurableSet.univ) ii (fun n => (hj n).1)
    ((hk.const_mul (factor a K+K)).add (hk.const_mul K))
    (cell_limit hx hy (zero_lt_one.trans ha.1) hp hq hs ht)
    (dom_limit hx hy a K hs)
    (cell_dom hx hy (zero_lt_one.trans ha.1) hp hq hs ht)
    (fun n => (hj n).2) iv
  rw [← hc] at hh
  exact ⟨hh.1,hh.2⟩

end StableHeat.SPDE.Dynkin

