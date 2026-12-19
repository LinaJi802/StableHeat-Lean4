import StableHeat.Bands.Sum
import StableHeat.Density.Joint
import StableHeat.Geometric.Profiles

/-! Window probabilities for heat averages. -/
noncomputable section
namespace StableHeat.Bands
open Set Real Filter Topology MeasureTheory SPDE
variable {a h s τ b C Q : ℝ}

abbrev Qr (a : ℝ) := q a (Lambda a)
abbrev Rr (a : ℝ) := ρ a (Lambda a)
abbrev Dr (a : ℝ) := Lambda a + 1/2
lemma Q_pos (ha : a ∈ Ioo (1:ℝ) 2) : 0 < Qr a := (rates ha).2.2.1
lemma Q_lt (ha : a ∈ Ioo (1:ℝ) 2) : Qr a < a-1 :=
  (rates ha).2.2.2.1.trans (rates ha).2.2.2.2
lemma unit_power (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) : (h^γ a)^Qr a = h^Rr a := by
  rw [← rpow_mul hh.le,gamma_q ha]
lemma unit_power_one (ha : a ∈ Ioo (1:ℝ) 2) (hh : 0 < h) :
    (h^γ a)^(1+Qr a) = h^(Lambda a) := by
  rw [← rpow_mul hh.le,(scaling_identities ha (l := Lambda a)).1]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω} {μ : State}

lemma large_window {f : Ω → ℝ} (hb : 0 < b) (hf : Measurable f) (hn : ∀ w, 0 ≤ f w)
    (hi : Integrable (fun w => exp (-(f w/b)) * f w) P)
    (hu : (∫ w, exp (-(f w/b)) * f w ∂P) ≤ C*b^(1+Q)) :
    P.real (band f b) ≤ C*2/exp (-1) * b^Q := by
  have he : P.real (band f b) * (exp (-1)*(b/2)) ≤ C*b^(1+Q) := by
    rw [← smul_eq_mul,← setIntegral_const,← integral_indicator (band_meas hf _)]
    refine le_trans (integral_mono ((integrable_const _).indicator (band_meas hf _)) hi ?_) hu
    intro w
    by_cases hw : w ∈ band f b
    · rw [indicator_of_mem hw]
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg ((div_le_one hb).mpr hw.2)))
        hw.1.le (by positivity) (exp_pos _).le
    · rw [indicator_of_notMem hw]; exact mul_nonneg (exp_pos _).le (hn _)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp (-1)*(b/2))
  refine he.trans_eq ?_
  rw [rpow_add hb,rpow_one]
  field_simp

def heat (X : Path Ω) (s h x : ℝ) (ω : Ω) := M h x (X s ω)
def amount (X Y : Path Ω) (s h x : ℝ) (ω : Ω) := heat X s h x ω + heat Y s h x ω

omit m in
lemma heat_nn (X : Path Ω) (s) (hh : 0 < h) (x ω) : 0 ≤ heat X s h x ω := M_nn hh _ _
omit m in
lemma amount_nn (X Y : Path Ω) (s) (hh : 0 < h) (x ω) : 0 ≤ amount X Y s h x ω :=
  add_nonneg (M_nn hh _ _) (M_nn hh _ _)

omit [IsProbabilityMeasure P] in
lemma heat_meas (hx : Solution N μ X u) (hs : 0 ≤ s) (hh : 0 < h) (x) :
    Measurable (heat X s h x) :=
  (eval_meas_nn (heatTest_data hh x).meas (heatTest_data hh x).nn).comp
    ((hx.adapted s hs).mono (ℱ.le s) le_rfl)

theorem heat_windows (hx : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ x, Windows P (heat X s h x) (h^γ a) (Qr a) (Dr a) C := by
  obtain ⟨K,hK,hk⟩ := hx.joint ha zero_lt_one 0 hτ
  obtain ⟨D,hD,hd⟩ := hx.very_small ha hτ
  refine ⟨max (K*2/exp (-1)) D,lt_max_of_lt_right hD,fun s hs h hh x => ?_⟩
  have hm := heat_meas hx (hτ.le.trans hs) hh x
  have hp := rpow_pos_of_pos hh (γ a)
  refine ⟨hm,fun t ht => ?_,fun t ht => ?_⟩
  · have he := (hk s hs h hh t ht x x (by simp)).1 h ⟨hh,le_rfl⟩
    rw [JointBound,one_mul] at he
    exact (large_window (Q := Qr a) (hp.trans_le ht) hm (heat_nn _ _ hh _)
      he.1 he.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (rpow_nonneg (hp.le.trans ht) _))
  · have he := hd s hs h hh t ht x
    rw [← unit_power ha hh,← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (rpow_nonneg hp.le _))
      (rpow_nonneg (add_nonneg zero_le_one (log_nonneg ((one_le_div ht.1).mpr ht.2))) _))

theorem windows (hx : Solution N μ X u) (hy : Solution N μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) :
    ∃ C > 0, ∀ s ≥ τ, ∀ h > 0, ∀ x, Windows P (amount X Y s h x) (h^γ a) (Qr a) (Dr a) C := by
  obtain ⟨C,hC,hc⟩ := heat_windows hx ha hτ
  obtain ⟨D,hD,hd⟩ := heat_windows hy ha hτ
  exact ⟨(C+D)*(1+logCost (Dr a)),mul_pos (add_pos hC hD) (add_pos zero_lt_one (logCost_pos _)),
    fun s hs h hh x => (hc s hs h hh x).add (hd s hs h hh x) (heat_nn _ _ hh _) (heat_nn _ _ hh _)
      (Geometric.time_pos ha).le (rpow_pos_of_pos hh _) (Q_pos ha).le hC.le hD.le⟩

end StableHeat.Bands
