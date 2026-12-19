import StableHeat.Both.Rescale

/-! Averaging the two error terms and proving the assertion at each
scale. There is no pointwise smallness assumption on I(h). -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE Geometric Bands
open scoped ENNReal
variable {a k h τ ξ : ℝ}

lemma normalize {k h : ℝ} (hk : 0 < k) (hh : 0 < h) (d q C : ℝ) :
    h^(-d)*(C*(k*h)^(d+q)) = C*k^(d+q)*h^q := by
  rw [mul_rpow hk.le hh.le,rpow_add hh d q,rpow_neg hh.le]
  have ht := rpow_pos_of_pos hh d
  field_simp

variable {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X Y : Path Ω} {u v : Density Ω} {μ : State}
  (θ : Measure ℝ) [IsFiniteMeasure θ] (T : ℝ)

def expense (a k h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  cost a k h w.1 (localDensity u w) (localDensity v w)
def restricted (a k h : ℝ) (u v : Density Ω) (w : Site Ω) :=
  cut a k (profile a h u w) (profile a h v w)

lemma expense_bound (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (hk : 1 ≤ k) :
    ∃ C > 0, ∀ h > 0, Budget (zone θ P τ T) (expense a k h u v) (C*h^Rr a) := by
  obtain ⟨B,hB,hb⟩ := low_zone θ T hx hy ha hτ (exponent_pos ha)
  obtain ⟨C,hC,hc⟩ := neighbor_zone θ T hx hy ha hτ (by norm_num : (0:ℝ) < 2)
  have kp := zero_lt_one.trans_le hk
  refine ⟨B*k^(exponent a+Qr a)+C*k^(1+Qr a),by positivity,fun h hh => ?_⟩
  have hp := rpow_pos_of_pos hh (γ a)
  have he := le_mul_of_one_le_left hp.le hk
  have h₁ := (hb h hh _ he).scale (rpow_nonneg hp.le (-exponent a))
  have h₂ := (hc h hh _ he).scale (inv_pos.mpr hp).le
  refine (h₁.add h₂).bigger ?_
  rw [normalize kp hp,← rpow_neg_one,normalize kp hp 1,unit_power ha hh,add_mul]

lemma averaged (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a) (hτ : 0 < τ) (hk : 1 ≤ k) (hξ : 0 < ξ) :
    ∃ C > 0, ∀ h > 0,
      ENNReal.ofReal (h^(-Rr a)) * (∫⁻ w, ENNReal.ofReal (restricted a k h u v w) ∂zone θ P τ T)
        ≤ ENNReal.ofReal ξ + ENNReal.ofReal C * I θ P τ T E u v h := by
  obtain ⟨B,hB,hb⟩ := expense_bound θ T hx hy ha hτ hk
  have he := div_pos hξ hB
  obtain ⟨C,hC,hc⟩ := physical ha E (zero_lt_one.trans_le hk) he
  refine ⟨C,hC,fun h hh => ?_⟩
  have H := ((hb h hh).scale he.le).scale (rpow_nonneg hh.le (-Rr a))
  have hb' : h^(-Rr a)*(ξ/B*(B*h^Rr a)) = ξ := by
    rw [rpow_neg hh.le]
    have hr := rpow_pos_of_pos hh (Rr a)
    field_simp
  have h' := H.bigger hb'.le
  have hL : (∫⁻ w, ENNReal.ofReal (restricted a k h u v w) ∂zone θ P τ T) ≤
      (∫⁻ w, ENNReal.ofReal (ξ/B*expense a k h u v w) ∂zone θ P τ T) +
        ENNReal.ofReal C * ∫⁻ w, Geometric.integrand E u v h w ∂zone θ P τ T := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' ((hb h hh).scale he.le).int.aemeasurable.ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [site_slices θ hx hτ.le T,site_slices θ hy hτ.le T] with w hs ht
    exact hc h hh w.1 _ _ hs.slice ht.slice
  refine (mul_le_mul_right hL _).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal C),I]
  apply add_le_add_left
  have hd := h'.cap
  simpa only [ENNReal.ofReal_mul (rpow_nonneg hh.le (-Rr a)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] using hd

end StableHeat.Both
