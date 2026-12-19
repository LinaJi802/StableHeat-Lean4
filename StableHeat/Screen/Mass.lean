import StableHeat.Screen.Grid

/-! Control of total mass under the change of measure. -/
noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal
open SPDE Poisson
variable {a b c d l s t r T L ε δ h x y z C D R : ℝ} {f g : ℝ → ℝ} {μ : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X : Path Ω} {u : Density Ω}


def massFee (a : ℝ) (μ : State) (c : ℝ) := c*mass μ + a*c^(a-1)*2

lemma mass_test (μ : State) (x c) : obs μ x (fun _ => c) = c * mass μ := by
  rw [← eval_one,← eval_scale]
  simp only [obs,mul_one]
  rfl

lemma score_mass (H : Hit a ε δ) (ht : t ∈ Icc (1:ℝ) 2) (hc : 0 < c)
    (μ : State) (x) :
    score μ a ε δ t x zero ≤ exp (massFee a μ c) * score μ a ε δ t x (fun _ => c) := by
  have hp := zero_lt_one.trans_le ht.1
  have hf := constant_data hc.le
  have h₀ := H.inputF data_zero
  have h := H.inputF hf
  have h₁ (r : ℝ) (hr : 0 < r) (y) :
      hazard a ε δ (fun _ => c) r y - hazard a ε δ zero r y ≤ a*c^(a-1) := by
    simpa only [zero,zero_add,P_const,hazard] using (h₀.rates_add hf H.pos.le hr y).2
  have h₁' (s) (hs : s ∈ Ioc 0 t) :
      Cost s t (hazard a ε δ zero) (hazard a ε δ (fun _ => c)) (a*c^(a-1)*2) := by
    have ha := zero_lt_one.trans H.ha.1
    exact (Cost.flat (fun _ hr => h₁ _ (hs.1.trans_le hr.1))).mono
      (mul_le_mul_of_nonneg_left (by linarith [hs.1,ht.2]) (by positivity))
  let E := exp (a*c^(a-1)*2)
  have he : 0 < E := exp_pos _
  have h₂ (y) : flow a ε δ zero t y ≤ E * flow a ε δ (fun _ => c) t y := by
    rw [flow,flow,mul_left_comm E]
    exact mul_le_mul_of_nonneg_left (h₀.compare h H.pos hp h₁' y) (rpow_nonneg H.small.1.le _)
  have h₃ : obs μ x (flow a ε δ zero t) ≤ E * obs μ x (flow a ε δ (fun _ => c) t) := by
    rw [← obs_scale]
    exact integral_mono (center_data (H.flowdata data_zero hp) x).integrable
      (center_data ((H.flowdata hf hp).scale he.le) x).integrable (fun y => h₂ _)
  have h₄ : obs μ x (Y a (pulse a ε) (fun _ => c) t) -
      obs μ x (Y a (pulse a ε) zero t) ≤ c*mass μ := by
    rw [← obs_sub _ _ (h.evolved hp) (h₀.evolved hp)]
    exact (le_abs_self _).trans (obs_bound _ _ (fun y => by
      have hh := h₀.add_bounds hf hp y
      simp only [zero,zero_add,P_const] at hh
      rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
      exact hh.2))
  rw [score,score,massFee,exp_add,mul_mul_mul_comm (exp _) (exp _)]
  exact mul_le_mul (by rw [Z,Z,← exp_add,exp_le_exp]; linarith only [h₄]) h₃
    (obs_nn _ _ (H.flowdata data_zero hp)) (mul_pos (exp_pos _) (exp_pos _)).le

lemma Spot.mass_transform (G : Spot N μ X u ε t x) (hc : 0 < c) :
    exp (-(massFee a μ c)) ≤
      ∫ ω, variableZ X t x (fun _ => c) ω ∂biased P a ε u t x := by
  have h₁ := score_lim G.S G.hd G.ha data_zero continuous_const G.he.1
  have h₂ := score_lim G.S G.hd G.ha (constant_data hc.le) continuous_const G.he.1
  have h : amount P a ε u X t x zero ≤ exp (massFee a μ c) *
      amount P a ε u X t x (fun _ => c) := by
    apply le_of_tendsto_of_tendsto h₁ (h₂.const_mul _)
    filter_upwards [eventually_hit G.ha G.he] with n hn
    rw [mul_left_comm (exp _)]
    exact mul_le_mul_of_nonneg_left (score_mass hn G.ht hc μ x) (rpow_nonneg G.he.1.le _)
  rw [amount_zero] at h
  rw [G.Z_expect,le_div_iff₀ G.pos,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact h

lemma prob_test {A : Set Ω} (hA : MeasurableSet A) {F : Ω → ℝ}
    (hi : Integrable F P) (hn : ∀ ω, 0 ≤ F ω) (h : ∀ ω ∈ A, C ≤ F ω) :
    P.real A*C ≤ ∫ ω, F ω ∂P := by
  rw [← smul_eq_mul,← setIntegral_const]
  exact (setIntegral_mono_on (integrable_const _) hi.integrableOn hA h).trans
    (setIntegral_le_integral hi (ae_of_all _ hn))

lemma measurable_mass : Measurable mass := by
  simpa using eval_meas_nn (constant_data (show (0:ℝ) ≤ 1 by norm_num)).meas
    (fun _ => zero_le_one)

lemma mass_tight (ha : a ∈ Ioo (1:ℝ) 2) (μ : State) :
    ∃ B > 0, ∀ {t x ε}, Spot N μ X u ε t x →
      (biased P a ε u t x).real {ω | B < mass (X t ω)} ≤ 1/8 := by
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
    (he.eventually (gt_mem_nhds (show 0 < 1/8*(1-exp (-1)) by positivity)))).exists
  have hc₀ : 0 < c := hc
  have hfee : 1-exp (-(massFee a μ c)) < 1/8*(1-exp (-1)) := hc'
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

end StableHeat.Mix
