import StableHeat.Low.Rescale

/-! Transfer to Lemma 2.9, including the zero-density convention. -/
noncomputable section
namespace StableHeat.Jump.Tune
open Real Set Filter Topology MeasureTheory SPDE Bands Geometric
open scoped ENNReal
variable (q : Tune) {a h k x : ℝ} {f g : ℝ → ℝ}

lemma energy_int (ha : 1 < a) (hf : Slice f) (hg : Slice g) :
    Integrable (Both.energy a f g) := by
  have hm : Measurable (Both.energy a f g) :=
    (Both.menergy a (Geometric.mconst (S := ℝ) hf.meas) (Geometric.mconst hg.meas)).comp
      (measurable_id'.prodMk measurable_id')
  exact ((Both.density_budget ha hf hg).mono hm (ae_of_all _ (Both.energy_nn _ _ _))
    (ae_of_all _ (Both.energy_le ha hf hg))).int

lemma R_sharp (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) (hf : Slice f) (hg : Slice g)
    (x) (hk : q.B ≤ k*h^γ a) :
    q.R a h x f g ≤ (2*q.L)^(a-1) * h^(Lambda a-1-Rr a) *
      Both.cut a k (rescale a h x f) (rescale a h x g) := by
  have hf' := Both.rescaled_slice a hh x hf
  have hg' := Both.rescaled_slice a hh x hg
  have hl := q.L_pos
  have hn := mul_nonneg (by positivity : 0 ≤ (2*q.L)^(a-1) * h^(Lambda a-1-Rr a))
    (below_nn k (Both.sum (rescale a h x f) (rescale a h x g)) (Both.Wj_nn a hf' hg'))
  rw [R,below]
  split
  next hb =>
    rcases (A_nn hh hf.nn hg.nn x).eq_or_lt with hz|hp
    · refine (q.kept_budget ha.1 hh hf hg x).le.trans ?_
      rw [← hz,mul_zero,mul_zero]; exact hn
    have ht := (div_le_iff₀ (rpow_pos_of_pos hh (γ a))).mpr (hb.trans hk)
    rw [← Both.sum_eq a hh] at ht
    rw [Both.cut,below,ite_eq_left ht,Both.Wj,← mul_assoc,
      Levy.affine_integral (sqrt_pos.mpr hh) x (q.kept a h x f g),
      ← integral_const_mul,← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sqrt_nonneg _)
      (q.kept_nn _ hh hf hg _ _)) ((energy_int ha.1 hf' hg').const_mul _)
        (ae_of_all _ (q.retained_bound ha hh hf hg hp hb))
  next => exact hn

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State} {τ : ℝ}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

def meanR (P : Measure Ω) (τ a h : ℝ) (u v : Density Ω) :=
  ∫ w, q.Rₛ a h u v w ∂zone θ P τ T

lemma meanR_nn (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (hτ : 0 ≤ τ) (hh : 0 < h) : 0 ≤ q.meanR θ T P τ a h u v := by
  apply integral_nonneg_of_ae
  filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hf hg
  exact q.R_nn _ hh hf.slice hg.slice _

lemma sharp_average (hx : Solution M μ X u) (hy : Solution M μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 ≤ τ) (hh : 0 < h) (h₁ : h ≤ 1)
    (hΛ : 1 ≤ Lambda a) (hk : q.B ≤ k*h^γ a) :
    ENNReal.ofReal (q.meanR θ T P τ a h u v) ≤ ENNReal.ofReal ((2*q.L)^(a-1)) *
      (ENNReal.ofReal (h^(-Rr a)) * ∫⁻ w, ENNReal.ofReal (Both.restricted a k h u v w)
        ∂zone θ P τ T) := by
  have hl := q.L_pos
  rw [meanR,← mul_assoc,← ENNReal.ofReal_mul (by positivity),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases hi : Integrable (q.Rₛ a h u v) (zone θ P τ T)
  swap
  · rw [integral_undef hi,ENNReal.ofReal_zero]; exact bot_le
  have hn : 0 ≤ᵐ[zone θ P τ T] q.Rₛ a h u v := by
      filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hf hg
      exact q.R_nn _ hh hf.slice hg.slice _
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_mono_ae
  filter_upwards [site_slices θ hx hτ T,site_slices θ hy hτ T] with w hf hg
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (q.R_sharp ha hh hf.slice hg.slice w.1 hk).trans ?_
  apply mul_le_mul_of_nonneg_right _ (below_nn _ _
    (Both.Wj_nn a (Both.rescaled_slice a hh _ hf.slice) (Both.rescaled_slice a hh _ hg.slice)))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rpow_le_rpow_of_exponent_ge hh h₁ (by linarith)
end StableHeat.Jump.Tune
