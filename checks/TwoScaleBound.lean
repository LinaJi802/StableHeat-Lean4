import checks.CloseCovariance

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

theorem Model.two_scale_bound (M : Model a) (hR : 1 ≤ R) (hμ : μ ≠ 0) :
    ∃ C > 0, ∀ {ε T x h l : ℝ} {f g : ℝ → ℝ},
      Spot N μ X w ε T x → ε ≤ h → h ≤ l → l ≤ 1 →
      Local a R 1 h f → Local a R 1 l g → Continuous f → Continuous g →
      |covariance (biased P a ε w T x) (variableZ X T x f) (variableZ X T x g)| ≤
        C*((h/l)^(2*omega a)+(h/T)^ρ a (Lambda a)) := by
  obtain ⟨D,hD,hd⟩ := M.separated_covariance (N := N) (X := X) (w := w) hR hμ
  let C := max D (exp (6*omega a))
  have hc : 0 < C := lt_max_of_lt_left hD
  refine ⟨C,hc,?_⟩
  intro ε T x h l f g H hh hl hl' J K hf hg
  obtain ⟨I⟩ := window J.hh hl
  have hp := J.hh
  have hq := K.hh
  have ht := zero_lt_one.trans_le H.ht.1
  rcases lt_or_ge I.third 1 with hr | hr
  · exact (basic_covariance H J.hg K.hg).trans ((I.close M.ha hr).trans
      (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (by positivity))
        (by positivity) hc.le))
  · have E : Gap.Separated ε T I := ⟨H.he,hh,hl'.trans H.ht.1,hr⟩
    exact (hd H E J K hf hg).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

lemma two_scales_power (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hl : h ≤ l) (ht : l ≤ T) :
    (h/l)^(2*omega a)+(h/T)^ρ a (Lambda a) ≤ 2*(h/l)^omega a := by
  have h₀ := hh.trans_le hl
  have hp := div_pos hh h₀
  have he := (div_le_one h₀).mpr hl
  have hw := (omega_bounds ha).1
  have hb := omega_le_rho ha
  rw [two_mul ((h/l)^omega a)]
  have h₁ : (h/l)^(2*omega a) ≤ (h/l)^omega a :=
    rpow_le_rpow_of_exponent_ge hp he (by linarith only [hw])
  have h₂ : (h/T)^ρ a (Lambda a) ≤ (h/l)^ρ a (Lambda a) :=
    rpow_le_rpow (div_pos hh (h₀.trans_le ht)).le
      (div_le_div_of_nonneg_left hh.le h₀ ht) (hw.le.trans hb)
  exact add_le_add h₁ (h₂.trans (rpow_le_rpow_of_exponent_ge hp he hb))

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.two_scale_bound
#print axioms StableHeat.Mix.two_scales_power

