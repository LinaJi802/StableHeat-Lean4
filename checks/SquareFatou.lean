import checks.EarnedMark

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}

variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω}
  {U V W : Ω → ℝ} {L : ℕ → Ω → ℝ} {E : ℕ → ℝ}

lemma sq_fatou (hi : ∀ n, Integrable (fun w => (L n w)^2) Q)
    (h : ∀ᵐ w ∂Q, Tendsto (fun n => L n w) atTop (𝓝 (W w)))
    (he : Tendsto (fun n => ∫ w, (L n w)^2 ∂Q) atTop (𝓝 B)) :
    Budget Q (fun w => (W w)^2) B := by
  have hl : ∀ᵐ w ∂Q, Tendsto (fun n => (L n w)^2) atTop (𝓝 ((W w)^2)) :=
    h.mono fun _ hw => hw.pow 2
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hi n).aemeasurable) hl
  have hn := ge_of_tendsto' he (fun n => integral_nonneg (fun _ => sq_nonneg _))
  apply budget_cap hm (ae_of_all _ fun _ => sq_nonneg _) hn
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
    (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans ?_)
  · apply lintegral_mono_ae
    filter_upwards [hl] with w hw
    exact (ENNReal.tendsto_ofReal hw).liminf_eq.ge
  suffices hl : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal ((L n w)^2) ∂Q)
      atTop (𝓝 (ENNReal.ofReal B)) from hl.liminf_eq.le
  apply (ENNReal.tendsto_ofReal he).congr'
  filter_upwards with n
  exact ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ fun _ => sq_nonneg _)

lemma lower_sq_bound (hs : 0 < s) (u v : ℝ) :
    (1-s) * u^2 ≤ v^2 + (1/s)*(u-v)^2 := by
  apply (mul_le_mul_iff_right₀ hs).mp
  field_simp
  nlinarith [sq_nonneg (s*u-(u-v)),mul_nonneg hs.le (sq_nonneg (u-v))]

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.sq_fatou
#print axioms StableHeat.Growth.Sampling.Quadratic.lower_sq_bound

