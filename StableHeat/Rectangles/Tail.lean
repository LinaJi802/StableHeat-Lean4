import StableHeat.Rectangles.Score
import StableHeat.Screen.Density

/-! Localizing the weighted expectation to a band of comparable positive densities. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R τ : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


lemma tilt_to_band (S : Solution N μ X u) (hε : 0 < ε) (hc : 0 < c) (t x) :
    total P a ε u t x ≤ P.real (band a ε c (16/c) u t x) +
      c * ∫ w in {w | 0 < u t w x}, exp (-(pulse a ε/2*u t w x)) ∂P := by
  let E := band a ε c (16/c) u t x
  let A := {w | 0 < u t w x}
  let F := fun w => exp (-(pulse a ε/2*u t w x))
  have hE : MeasurableSet E := band_m S ε c (16/c) t x
  have hA : MeasurableSet A := measurableSet_lt measurable_const (S.predictable.sample t x)
  have hp := pulse_pos a hε
  have hi : Integrable F P := density_exp_int S (by positivity) t x
  have hw : Integrable (weightAt a ε u t x) P := by
    have hm := S.predictable.sample t x
    apply Integrable.of_bound (show Measurable (weightAt a ε u t x) by
      unfold weightAt tilt bump; fun_prop).aestronglyMeasurable 1
    filter_upwards with w
    rw [Real.norm_eq_abs,weightAt,abs_of_nonneg (tilt_bd a hε (S.nonneg _ _ _)).1]
    exact (tilt_bd a hε (S.nonneg _ _ _)).2
  have he : P.real E = ∫ w, E.indicator (fun _ => (1:ℝ)) w ∂P := by
    rw [integral_indicator hE,setIntegral_const,smul_eq_mul,mul_one]
  rw [he,← integral_indicator hA,← integral_const_mul,← integral_add
    ((integrable_const _).indicator hE) ((hi.indicator hA).const_mul c)]
  refine integral_mono hw (((integrable_const _).indicator hE).add
    ((hi.indicator hA).const_mul c)) fun w => ?_
  by_cases h : w ∈ E
  · rw [indicator_of_mem h]
    exact (tilt_bd a hε (S.nonneg _ _ _)).2.trans (le_add_of_nonneg_right
      (mul_nonneg hc.le (indicator_nonneg (fun _ _ => (exp_pos _).le) _)))
  rw [indicator_of_notMem h,zero_add]
  rcases (S.nonneg t w x).eq_or_lt with h₀|h₀
  · rw [indicator_of_notMem (show w ∉ A from not_lt.mpr h₀.ge),weightAt,tilt,bump,← h₀]
    simp
  rw [indicator_of_mem (show w ∈ A from h₀)]
  unfold F
  rw [div_mul_eq_mul_div]
  exact bump_tail hc (mul_pos hp h₀).le h

lemma band_on_box (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∃ K > 0,
      ∀ t ∈ Icc τ T, ∀ x, |x| ≤ D → DensityPoint P X u t x →
      ∀ ε ∈ Ioc (0:ℝ) (min 1 τ), K*ε^ρ a (Lambda a) ≤ P.real (band a ε c (16/c) u t x) := by
  obtain ⟨K,hK,hl⟩ := tilt_on_box S ha hμ hτ hT D
  obtain ⟨C,hC,hh⟩ := S.density_upper ha hτ
  let c := K/2*2^(-q a (Lambda a))/C
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min 1 c,⟨lt_min zero_lt_one hc,min_le_left ..⟩,K/2,half_pos hK,?_⟩
  intro t ht x hx hd ε hε
  have he := (hl t ht x hx hd ε hε).trans (tilt_to_band S hε.1 (lt_min zero_lt_one hc) t x)
  have hu := hh _ ht.1 _ hd _ (half_pos (pulse_pos a hε.1))
  have hp := mul_le_mul_of_nonneg_left hu (le_min zero_le_one hc.le)
  rw [pulse_power ha hε.1] at hp
  have ht' := hp.trans (mul_le_mul_of_nonneg_right (min_le_right 1 c)
    (by have := hε.1; positivity))
  have hm : c * (C * (ε ^ ρ a (Lambda a) / 2 ^ (-q a (Lambda a)))) =
      K/2 * ε ^ ρ a (Lambda a) := by
    unfold c
    field_simp
  linarith only [he,ht',hm]

end StableHeat.Mix
