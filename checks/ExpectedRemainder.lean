import checks.IntervalBalance

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
namespace Quadratic
open Grid
variable {a s t r T B C u v : ℝ} {n : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {ρ : Ω × Mark → ℝ≥0∞}
  {G H : Ω × Mark → ℝ} {W W' : Ω → ℝ} {A : Set Ω}

variable {F : Ω → ℝ → ℝ → ℝ} {J : Ω × Mark → ℝ} {b : ℝ}

lemma jump_dominated (hJ : Integrable (fun q => (ρ q).toReal * J q) (roll Q a s t)) :
    ENNReal.ofReal (∫ q, (ρ q).toReal * J q ∂roll Q a s t) ≤
      ∫⁻ q, ρ q * ENNReal.ofReal (J q) ∂roll Q a s t := by
  let f := fun q => (ρ q).toReal * J q
  have hi : Integrable (fun q => max (f q) 0) (roll Q a s t) :=
    hJ.pos_part
  refine (ENNReal.ofReal_le_ofReal
    (integral_mono hJ hi (fun _ => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => le_max_right _ _)]
  apply lintegral_mono
  intro q
  simp only [f,ENNReal.ofReal_max,ENNReal.ofReal_zero,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact max_le (mul_le_mul' ENNReal.ofReal_toReal_le le_rfl) bot_le

theorem expected_lower [IsProbabilityMeasure P] (C₀ : Balance N Q T ρ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (hF : ∀ᵐ w ∂Q, Fine s t (F w)) (hm : MarkReal ℱ J)
    (hJ : Integrable (fun q => (ρ q).toReal * J q) (roll Q a s t))
    (hl : ∀ᵐ w ∂Q, ∀ p : Mark, p.1 ∈ Ioc s t → N.N w {p} ≠ 0 →
      Tendsto (fun n => termAt (F w) n s t p.1) atTop (𝓝 (J (w,p))))
    (hi : ∀ n, Integrable (fun w => splitSum (F w) n s t) Q)
    (hb : Tendsto (fun n => ∫ w, splitSum (F w) n s t ∂Q) atTop (𝓝 b)) :
    (∫ q, (ρ q).toReal * J q ∂roll Q a s t) ≤ b := by
  have hn (n) : ∀ᵐ w ∂Q, 0 ≤ splitSum (F w) n s t :=
    hF.mono fun _ hw => split_nn hst hw n
  have h₀ := ge_of_tendsto hb (Eventually.of_forall fun n => integral_nonneg_of_ae (hn n))
  apply (ENNReal.ofReal_le_ofReal_iff h₀).mp
  refine (jump_dominated hJ).trans ?_
  rw [← interval_balance C₀ hs ht hm.ofReal]
  have hv := lintegral_liminf_le' (u := atTop)
    (f := fun n w => ENNReal.ofReal (splitSum (F w) n s t))
    (μ := Q) (fun n => (hi n).aemeasurable.ennreal_ofReal)
  refine le_trans ?_ (hv.trans (le_of_eq ?_))
  · apply lintegral_mono_ae
    filter_upwards [C₀.ac.ae_le (noise_sfinite N),C₀.ac.ae_le N.simple_marks,hF,hl]
      with w hw hn hf hh
    exact atomic_lower hn hst hf hh
  · apply Tendsto.liminf_eq
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hb).congr'
      (Eventually.of_forall fun n => ofReal_integral_eq_lintegral_ofReal (hi n) (hn n))

end Quadratic

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.Quadratic.jump_dominated
#print axioms StableHeat.Growth.Sampling.Quadratic.expected_lower

