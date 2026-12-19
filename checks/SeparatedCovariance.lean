import checks.DampedMinor

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D ε δ : ℝ} {f g : ℝ → ℝ} {u v F G : SpaceTime}
open SPDE Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {μ : State} {X : Path Ω} {w : Density Ω}
variable {h b c R : ℝ} {I : Window h l}

theorem Model.separated_covariance (M : Model a) (hR : 1 ≤ R) (hμ : μ ≠ 0) :
    ∃ C > 0, ∀ {ε T x h l : ℝ} {I : Window h l} {f g : ℝ → ℝ},
      Spot N μ X w ε T x → Gap.Separated ε T I →
      Local a R 1 h f → Local a R 1 l g → Continuous f → Continuous g →
      |covariance (biased P a ε w T x) (variableZ X T x f) (variableZ X T x g)| ≤
        C*((h/l)^(2*omega a)+(h/T)^ρ a (Lambda a)) := by
  obtain ⟨D,hD,hd⟩ := Gap.Separated.terminal_minor M hR μ
  obtain ⟨c,hc,hlo⟩ := M.terminal_lower hμ
  let A := 2*(M.responseC R * mass μ)*(M.edge * mass μ)^2
  have hm := mass_nn μ
  have h₁ := M.response_pos hR
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨(D+A)/c^2,by positivity,?_⟩
  intro ε T x h l I f g H E J K hf hg
  have hp := zero_lt_one.trans_le H.ht.1
  have hh := H.he.2.trans H.ht.1
  have hl := K.hh
  have hj := J.hh
  have hb := damped_minor_bound
    (damping_bounds M.ha H.he.1 hp (J.hg.add K.hg) μ x)
    (hd E J K x) (M.damping_diff H.he.1 E.hh J K.hg H.ht.1 μ x)
    (M.terminal_upper H.he hh J.hg μ x) (M.terminal_upper H.he hh K.hg μ x)
  rw [H.normalized_covariance J.hg K.hg hf hg]
  have ht := hlo ε E.he T H.ht.1 x H.hx
  refine (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc)
    (pow_le_pow_left₀ hc.le ht 2)).trans ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply hb.trans
  rw [mul_right_comm (2*(M.responseC R * mass μ)),mul_add (D+A)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (by positivity))
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity))

end StableHeat.Mix

#print axioms StableHeat.Mix.Model.separated_covariance

