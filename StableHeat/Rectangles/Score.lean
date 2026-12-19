import StableHeat.Transform.Bias

/-!
# Uniform lower bound on compact rectangles

We keep an arbitrary positive distance τ from time zero. The starting
measure need not charge the spatial interval of the rectangle.
-/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R τ : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}

lemma dirac_on_strip (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ B > 0, ∀ L ≥ 0, ∀ t ≥ τ, ∀ x, Y a L zero t x ≤ B := by
  obtain ⟨B,hB,hb⟩ := (spectral.1 a ha).upper_bound (1/3) (by norm_num) (by norm_num)
  refine ⟨τ^(-p a)*B,by positivity,fun L hL t ht x => ?_⟩
  rw [Y_zero]
  have ht' := hτ.trans_le ht
  apply ((Shooting.canonical a ha).dominates (Shooting.canonical_even ha) hL ht' x).trans
  rw [Profile.selfsimilar,← F_eq ha]
  exact mul_le_mul
    (rpow_le_rpow_of_nonpos hτ ht (by linarith [one_lt_p ha]))
    ((hb _).trans (mul_le_of_le_one_right hB.le
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x/√t)]))))
    ((spectral.1 a ha).positive _).le (by positivity)

lemma Model.score_on_box (M : Model a) (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ C > 0, ∀ {ε δ t x}, Hit a ε δ → ε ≤ t → t ∈ Icc τ T → |x| ≤ D →
      C ≤ score μ a ε δ t x zero := by
  obtain ⟨R,hR,h⟩ := mass_compact hμ
  obtain ⟨B,hB,hb⟩ := dirac_on_strip M.ha hτ
  obtain ⟨c,hc,he⟩ := M.lower ((R+D)/√τ)
  have hp := amp_pos (Lambda a) (hτ.trans_le hT)
  refine ⟨exp (-(B*mass μ)) * ((μ : Measure ℝ).real (Icc (-R) R) * (c * amp (Lambda a) T)),
    by positivity,?_⟩
  intro ε δ t x H hε ht hx
  have ht' := hτ.trans_le ht.1
  refine mul_le_mul (exp_le_exp.mpr (neg_le_neg (obs_sup μ x
    ((H.inputF data_zero).evolved ht') (hb _ (pulse_pos a H.small.1).le _ ht.1))))
    (obs_floor μ x (H.flowdata data_zero ht') ?_) (by positivity) (exp_pos _).le
  intro y hy
  have hxy : |(y-x)/√t| ≤ (R+D)/√τ := by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos_of_pos hτ)
      (sqrt_le_sqrt ht.1)).trans (div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add (abs_le.mpr hy) hx)) (sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht' ht.2
    (by linarith [M.lam] : -(Lambda a+1/2) ≤ 0)) hc.le).trans (he H hε _ hxy)

lemma tilt_on_box (S : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2)
    (hμ : μ ≠ 0) (hτ : 0 < τ) (hT : τ ≤ T) (D : ℝ) :
    ∃ c > 0, ∀ t ∈ Icc τ T, ∀ x, |x| ≤ D → DensityPoint P X u t x →
      ∀ ε ∈ Ioc (0:ℝ) (min 1 τ), c*ε^ρ a (Lambda a) ≤ total P a ε u t x := by
  obtain ⟨M⟩ := model ha
  obtain ⟨c,hc,he⟩ := M.score_on_box hμ hτ hT D
  refine ⟨c,hc,?_⟩
  intro t ht x hx hd ε hε
  rw [← amount_zero P X,mul_comm]
  apply ge_of_tendsto (score_lim S hd ha data_zero continuous_const hε.1)
  filter_upwards [eventually_hit ha ⟨hε.1,le_trans hε.2 (min_le_left ..)⟩] with n hn
  exact mul_le_mul_of_nonneg_left (he hn ((le_trans hε.2 (min_le_right ..)).trans ht.1)
    ht hx) (rpow_nonneg hε.1.le _)

end StableHeat.Mix
