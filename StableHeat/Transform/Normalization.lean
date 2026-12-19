import StableHeat.Transform.Score

/-! Uniform normalization, including measures with no mass near the center. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}


lemma mass_pos (hμ : μ ≠ 0) : 0 < mass μ :=
  lt_of_le_of_ne (mass_nn _) (Ne.symm (mt (mass_zero μ).mp hμ))

lemma mass_compact (hμ : μ ≠ 0) :
    ∃ R ≥ 0, 0 < (μ : Measure ℝ).real (Icc (-R) R) := by
  by_contra! hn
  have he : (⋃ n : ℕ, Icc (-(n:ℝ)) n) = univ := by
    ext y
    obtain ⟨n,hn⟩ := exists_nat_gt |y|
    exact iff_of_true (mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩) (mem_univ _)
  have h₀ (n : ℕ) : (μ : Measure ℝ) (Icc (-(n:ℝ)) n) = 0 := by
    have hh := le_antisymm (hn n (by positivity)) measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hh |>.resolve_right (measure_ne_top _ _)
  have hp := measure_iUnion_null h₀
  rw [he,← FiniteMeasure.ennreal_mass,ENNReal.coe_eq_zero,FiniteMeasure.mass_zero_iff] at hp
  exact hμ hp

lemma obs_sup (μ : State) (x) (hf : Data f) (hb : ∀ y, f y ≤ C) :
    obs μ x f ≤ C * mass μ :=
  (le_abs_self _).trans (obs_bound _ _ (fun y => by rw [abs_of_nonneg (hf.nn y)]; exact hb _))

lemma obs_floor (μ : State) (x) (hf : Data f)
    (h : ∀ y ∈ Icc (-R) R, c ≤ f (y-x)) :
    (μ : Measure ℝ).real (Icc (-R) R) * c ≤ obs μ x f := by
  have he : ∫ y in Icc (-R) R, c ∂(μ : Measure ℝ) ≤
      ∫ y in Icc (-R) R, center x f y ∂(μ : Measure ℝ) :=
    setIntegral_mono_on (integrable_const _)
      (center_data hf x).integrable.integrableOn measurableSet_Icc h
  rw [setIntegral_const,smul_eq_mul] at he
  exact he.trans (setIntegral_le_integral (center_data hf x).integrable
    (ae_of_all _ (center_data hf x).nn))

lemma amp_bound (ha : a ∈ Ioo (1:ℝ) 2) (ht : 1 ≤ t) : amp (Lambda a) t ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos ht
    (by linarith [(gamma_pos ha).trans (Lambda_bounds ha).1])

lemma wide_bound (ha : a ∈ Ioo (1:ℝ) 2) (ht : 1 ≤ t) (x) : wide (Lambda a) t x ≤ 1 :=
  (bell_le _ (by norm_num) (zero_lt_one.trans_le ht) _).trans (amp_bound ha ht)

lemma dirac_bound (ha : a ∈ Ioo (1:ℝ) 2) :
    ∃ B > 0, ∀ L ≥ 0, ∀ t ≥ 1, ∀ x, Y a L zero t x ≤ B := by
  obtain ⟨B,hB,hb⟩ := (spectral.1 a ha).upper_bound (1/3) (by norm_num) (by norm_num)
  refine ⟨B,hB,fun L hL t ht x => ?_⟩
  rw [Y_zero]
  apply ((Shooting.canonical a ha).dominates (Shooting.canonical_even ha) hL (zero_lt_one.trans_le ht) x).trans
  have hp : t^(-p a) ≤ 1 := rpow_le_one_of_one_le_of_nonpos ht (by linarith [one_lt_p ha])
  rw [Profile.selfsimilar,← F_eq ha]
  exact (mul_le_of_le_one_left ((spectral.1 a ha).positive _).le hp).trans
    ((hb _).trans (mul_le_of_le_one_right hB.le
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x/√t)]))))

namespace Model
variable (M : Model a)

lemma integral_upper (μ : State) (H : Hit a ε δ) (ht : 1 ≤ t) (x) (hf : Data f) :
    obs μ x (flow a ε δ f t) ≤ M.edge*mass μ :=
  obs_sup μ x (H.flowdata hf (zero_lt_one.trans_le ht)) (fun _ =>
    (M.wide_upper H hf (H.small.2.trans ht) _).trans
      (mul_le_of_le_one_right M.edge_pos.le (wide_bound M.ha ht _)))

lemma score_bound (μ : State) (H : Hit a ε δ) (ht : 1 ≤ t) (x) (hf : Data f) :
    score μ a ε δ t x f ∈ Icc 0 (M.edge * mass μ) := by
  have ht' := zero_lt_one.trans_le ht
  have he := Z_bd μ x ((H.inputF hf).evolved ht')
  have hn := obs_nn μ x (H.flowdata hf ht')
  exact ⟨mul_nonneg he.1.le hn,(mul_le_of_le_one_left hn he.2).trans (M.integral_upper μ H ht x hf)⟩

include M in
lemma score_lower (hμ : μ ≠ 0) :
    ∃ C > 0, ∀ {ε δ t x}, Hit a ε δ → t ∈ Icc (1:ℝ) 2 → |x| ≤ 1 →
      C ≤ score μ a ε δ t x zero := by
  obtain ⟨R,hR,h⟩ := mass_compact hμ
  obtain ⟨B,hB,hb⟩ := dirac_bound M.ha
  obtain ⟨c,hc,he⟩ := M.lower (R+1)
  have hp := amp_pos (Lambda a) (show (0:ℝ) < 2 by norm_num)
  refine ⟨exp (-(B*mass μ)) * ((μ : Measure ℝ).real (Icc (-R) R) * (c * amp (Lambda a) 2)),
    by positivity,?_⟩
  intro ε δ t x H ht hx
  have ht' := zero_lt_one.trans_le ht.1
  refine mul_le_mul (exp_le_exp.mpr (neg_le_neg (obs_sup μ x
    ((H.inputF data_zero).evolved ht') (hb _ (pulse_pos a H.small.1).le _ ht.1))))
    (obs_floor μ x (H.flowdata data_zero ht') ?_) (by positivity) (exp_pos _).le
  intro y hy
  have hxy : |(y-x)/√t| ≤ R+1 := by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) (one_le_sqrt.mpr ht.1)).trans
      ((abs_sub _ _).trans (add_le_add (abs_le.mpr hy) hx))
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht' ht.2
    (by linarith [M.lam] : -(Lambda a+1/2) ≤ 0)) hc.le).trans (he H (H.small.2.trans ht.1) _ hxy)

end Model
end StableHeat.Mix
