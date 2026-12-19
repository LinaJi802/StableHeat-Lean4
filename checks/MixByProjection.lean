import checks.EntranceByDerivative
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


theorem mix_by_projection (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) (hb : 0 < b)
    (S : Solution N μ X u) :
    0 < omega a ∧ ∃ c > 0, ∃ C > 0, ∀ᵐ z ∂spacetime,
      z.1 ∈ Icc (1:ℝ) 2 → |z.2| ≤ 1 → ∀ ε ∈ Ioc (0:ℝ) 1,
      (let Q := biased P a ε u z.1 z.2
       total P a ε u z.1 z.2 ∈ Icc (c * ε^ρ a (Lambda a)) (C * ε^ρ a (Lambda a)) ∧
       IsProbabilityMeasure Q ∧
       (∀ h ∈ Icc ε 1, ∀ L ∈ Ioc (0:ℝ) 1, ∀ f, Gaussian b L f →
         (∫ ω, 1 - Observable a X z.1 z.2 h f ω ∂Q) ≤ C*L^(a-1)) ∧
       (∀ h l, ε ≤ h → h ≤ l → l ≤ 1 → ∀ f g, Gaussian b 1 f → Gaussian b 1 g →
         |covariance Q (Observable a X z.1 z.2 h f) (Observable a X z.1 z.2 l g)| ≤
           C*(h/l)^omega a)) := by
  obtain ⟨M⟩ := model ha
  let R := max 1 (1/b)
  have hr : 1 ≤ R := le_max_left _ _
  obtain ⟨c,hc,A,hA,h₀⟩ := M.total_asymp hμ S
  obtain ⟨B,_,h₁⟩ := entrance_by_derivative (N := N) (X := X) (w := u) ha hb μ
  obtain ⟨D,hD,h₂⟩ := M.two_scale_bound (N := N) (X := X) (w := u) hr hμ
  let C := max A (max B (D*2))
  have hC : 0 < C := lt_max_of_lt_left hA
  refine ⟨(omega_bounds ha).1,c,hc,C,hC,?_⟩
  filter_upwards [S.density_point] with z hz ht hx ε hε
  obtain ⟨hn,H⟩ := h₀ hz ht hx hε
  refine ⟨⟨hn.1,hn.2.trans (mul_le_mul_of_nonneg_right
    (le_max_left ..) (rpow_nonneg hε.1.le _))⟩,H.prob,?_,?_⟩
  · intro h hh L hL f hf
    exact (h₁ H hh hL hf).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (rpow_nonneg hL.1.le _))
  · intro h l hh hl hl' f g hf hg
    have hc₁ := hf.1
    have hc₂ := hg.1
    have hp := hε.1.trans_le hh
    have hq := hp.trans_le hl
    have J : Local a R 1 h (test a h f) :=
      local_test hb hr (le_max_right ..) hf.1 zero_le_one hf.2 hp
    have K : Local a R 1 l (test a l g) :=
      local_test hb hr (le_max_right ..) hg.1 zero_le_one hg.2 hq
    have he := h₂ H hh hl hl' J K (by unfold test; fun_prop) (by unfold test; fun_prop)
    have hd : 0 ≤ D := hD.le
    refine he.trans ((mul_le_mul_of_nonneg_left
      (two_scales_power ha hp hl (hl'.trans ht.1)) hd).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)

end StableHeat.Mix

#print axioms StableHeat.Mix.mix_by_projection

