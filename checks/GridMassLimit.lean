import checks.GridDensityTail

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}
variable {J : ℕ} {η : ℝ}

lemma mass_cutoff (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (hη : 0 < η) :
    ∃ B > 0, ∀ {t x ε}, Spot N μ X w ε t x →
      (biased P a ε w t x).real {ω | B < mass (X t ω)} ≤ η := by
  have h := sub_pos.mpr ha.1
  have hl : Tendsto (massFee a μ) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [massFee,zero_mul,zero_rpow h.ne',mul_zero,add_zero] using!
      (show Continuous (massFee a μ) from (continuous_id'.mul continuous_const).add
        ((continuous_const.mul (continuous_id'.rpow_const (fun _ => .inr h.le))).mul
          continuous_const)).continuousAt (x := 0) |>.tendsto
  have he : Tendsto (fun c => 1-exp (-(massFee a μ c))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero,exp_zero,sub_self] using!
      ((Real.continuous_exp.continuousAt.tendsto.comp hl.neg).const_sub 1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hp : 0 < 1-exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨c,hc,hc'⟩ := (Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)
    (he.eventually (gt_mem_nhds (show 0 < η*(1-exp (-1)) by positivity)))).exists
  have hc₀ : 0 < c := hc
  have hfee : 1-exp (-(massFee a μ c)) < η*(1-exp (-1)) := hc'
  refine ⟨c⁻¹,by positivity,?_⟩
  intro t x ε G
  have hQ := G.prob
  have hf := constant_data hc₀.le
  have hi := G.variable_int hf
  have hA : MeasurableSet {ω | c⁻¹ < mass (X t ω)} :=
    measurableSet_lt measurable_const (measurable_mass.comp
      ((G.S.adapted t G.hd.1.le).mono (ℱ.le _) le_rfl))
  have h₁ := prob_test hA ((integrable_const (1:ℝ)).sub' hi)
    (fun ω => sub_nonneg.mpr (Z_bd _ _ hf).2) (C := 1-exp (-1)) (fun ω hω => by
      rw [variableZ,Z,mass_test]
      apply sub_le_sub_left
      rw [exp_le_exp,neg_le_neg_iff]
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ hc₀).mp (show c⁻¹ < mass (X t ω) from hω).le)
  rw [integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul] at h₁
  exact le_of_mul_le_mul_right (h₁.trans ((sub_le_sub_left (G.mass_transform hc₀) _).trans
    hfee.le)) hp


theorem grid_mass_limit (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) (hη : 0 < η) :
    ∀ᶠ B in atTop, ∀ {t x ε}, Spot N μ X w ε t x →
      (biased P a ε w t x).real {ω | B < mass (X t ω)} ≤ η := by
  obtain ⟨b,_,hb⟩ := mass_cutoff (N := N) (X := X) (w := w) ha μ hη
  filter_upwards [eventually_ge_atTop b] with B hB t x ε H
  have hp := H.prob
  exact (measureReal_mono (fun _ h => lt_of_le_of_lt hB h)).trans (hb H)

end StableHeat.Mix

#print axioms StableHeat.Mix.mass_cutoff
#print axioms StableHeat.Mix.grid_mass_limit

