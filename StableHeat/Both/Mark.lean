import StableHeat.Both.Compact

/-! Lower bound in the branching measure and the scalar substitution
r = F(z) (f+g)^(1/a) l. -/
noncomputable section
namespace StableHeat.Both
open Real Set Filter Topology MeasureTheory SPDE SPDE.Dynkin Geometric
open scoped ENNReal
variable {a η t s u v k : ℝ}

lemma levy_bound (ha : a ∈ Ioo (1:ℝ) 2) {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    ENNReal.ofReal (cAlpha a * 2^(-1-a) * ∫ r in (1:ℝ)..2, f r) ≤
      ∫⁻ r, ENNReal.ofReal (f r) ∂nu a := by
  have hc := Levy.c_pos ha
  rw [nu,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf.measurable.ennreal_ofReal,
    intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal
      hf.integrableOn_Ioc (ae_of_all _ hn),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (setLIntegral_mono' measurableSet_Ioc ?_) (lintegral_mono_set
    (show Ioc (1:ℝ) 2 ⊆ Ioi 0 from fun _ h => zero_lt_one.trans h.1))
  intro r hr
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (zero_lt_one.trans hr.1) hr.2 (by linarith [ha.1])) hc.le)) _

theorem separation (ha : a ∈ Ioo (1:ℝ) 2) (he : 0 < η) (hl : η ≤ 1) :
    ∃ C > 0, ∀ t s, 0 ≤ t → 0 ≤ s → t+s=1 → η ≤ |t-s| →
      ∀ u ≥ 0, ∀ v ≥ 0, ENNReal.ofReal C ≤
        ∫⁻ r, ENNReal.ofReal (contrast a t s 1 u v r) ∂nu a := by
  obtain ⟨C,hC,h⟩ := uniform (zero_lt_one.trans ha.1) he hl
  have hc := Levy.c_pos ha
  refine ⟨cAlpha a * 2^(-1-a)*C,by positivity,fun t s ht hs hts hd u hu v hv =>
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (h t s ht hs hts hd u hu v hv) (by positivity))).trans ?_⟩
  exact levy_bound ha (by unfold contrast wave; fun_prop) (fun _ => sq_nonneg _)

lemma substitution (hk : 0 < k) {f : ℝ → ℝ≥0∞} (hm : Measurable f) (a) :
    (∫⁻ z, f z ∂nu a) = ENNReal.ofReal (k^a) * ∫⁻ r, f (r/k) ∂nu a := by
  have h := Levy.dilate (inv_pos.mpr hk) a hm
  rw [inv_rpow hk.le,rpow_neg hk.le,inv_inv] at h
  simpa only [div_eq_inv_mul] using h

def lin (E : Ground a) (b : ℝ → ℝ) (y w : ℝ) :=
  G E y * root a (b y / w) / (F a y * pair b (G E))

lemma one_wave (ha : a ∈ Ioo (1:ℝ) 2) (E : Ground a)
    (b : ℝ → ℝ) (y) (hb : 0 ≤ b y) (hw : 0 < k) (r : ℝ) :
    √(jumpRatio E b (y,r/(F a y*root a k))) =
    wave (root a (b y/k)) 1 (lin E b y k) r := by
  have hp := (spectral.1 a ha).positive y
  have ht : 0 < root a k := rpow_pos_of_pos hw _
  have he : root a (b y/k) = root a (b y) / root a k := div_rpow hb hw.le _
  have h₁ : -(F a y*root a (b y)*(r/(F a y*root a k))) = -r*root a (b y/k) := by
    rw [he]; field_simp
  have h₂ : G E y * root a (b y)*(r/(F a y*root a k))/pair b (G E) = lin E b y k*r := by
    rw [lin,he]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [jumpRatio,hit,hit,h₁,h₂,sqrt_mul (exp_pos _).le,wave]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add,add_halves]

end StableHeat.Both
