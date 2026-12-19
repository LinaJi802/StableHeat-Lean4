import StableHeat.Heat.Iteration

/-!
# Comparison for nonnegative solutions

On a fixed horizon T a normalized positive discrepancy is multiplied by
at most 1-1/E(T) at each iteration. This deals with the integrable time
singularity without taking an uncountable spatial supremum under an integral.
-/
noncomputable section
namespace StableHeat.Heat
open Set Real Filter Topology MeasureTheory
variable {a c t T : ℝ} {Q R D u v : SpaceTime}

lemma contract (hc : 0 ≤ c) (hT : 0 < T) (hn : ∀ t > 0, ∀ x, 0 ≤ Q t x)
    (h₀ : ∀ s ∈ Ioc (0:ℝ) T, ∀ y, u s y ≤ Q s y)
    (h : ∀ b ≥ (0:ℝ), (∀ s ∈ Ioc (0:ℝ) T, ∀ y, u s y ≤ b * Q s y) →
      ∀ t ∈ Ioc (0:ℝ) T, ∀ x, E c t * u t x ≤ (E c t-1)*(b*Q t x))
    (x : ℝ) : u T x ≤ 0 := by
  let d := 1 - (E c T)⁻¹
  have h1 : 1 ≤ E c T := by simpa using E_mono hc hT.le
  have hd : 0 ≤ d := sub_nonneg.mpr (inv_le_one_of_one_le₀ h1)
  have hdl : d < 1 := sub_lt_self _ (inv_pos.mpr (E_pos _ _))
  have iter (n : ℕ) : ∀ t ∈ Ioc (0:ℝ) T, ∀ y, u t y ≤ d^n * Q t y := by
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      intro t ht y
      have he := h (d^n) (pow_nonneg hd _) ih t ht y
      have hh : E c t-1 ≤ E c t*d := by
        unfold d
        rw [mul_sub,mul_one,sub_le_sub_iff_left,← div_eq_mul_inv]
        exact (div_le_one (E_pos _ _)).mpr (E_mono hc ht.2)
      apply le_of_mul_le_mul_left _ (E_pos c t)
      refine he.trans ?_
      rw [pow_succ',mul_assoc d (d^n),← mul_assoc (E c t)]
      exact mul_le_mul_of_nonneg_right hh (mul_nonneg (pow_nonneg hd _) (hn _ ht.1 _))
  have he := ge_of_tendsto ((tendsto_pow_atTop_nhds_zero_of_lt_one hd hdl).mul_const (Q T x))
    (.of_forall fun n => iter n T (right_mem_Ioc.mpr hT) x)
  simpa only [zero_mul] using he

lemma tilt_gap (H : Cap a Q c) (K' : Cap a R c) (hu : Within Q u) (hv : Within R v)
    (ht : 0 < t) {x z : ℝ} (hz : 0 ≤ z) (h : u t x - v t x ≤ z) :
    tilted a c u t x - tilted a c v t x ≤ E c t * k c t * z := by
  unfold tilted
  rw [← mul_sub,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (E_pos _ _).le
  have hk := (k_rate H.pos).nn t ht
  rcases le_total (u t x) (v t x) with h₁|h₁
  · exact (sub_nonpos.mpr (pow_mono_residual H.expnt.1 (hu.nn t ht x) h₁
      (K'.rate hv ht x))).trans (mul_nonneg hk hz)
  · have he := rpow_le_rpow (hv.nn _ ht x) h₁ (zero_lt_one.trans H.expnt.1).le
    linarith [mul_le_mul_of_nonneg_left h hk]

lemma J_gap (H : Cap a Q c) (K' : Cap a R c) (hu : Within Q u) (hv : Within R v)
    (hD : Free D) (ht : 0 < t) (h : ∀ s ∈ Ioc (0:ℝ) t, ∀ y, u s y - v s y ≤ D s y) (x : ℝ) :
    J (tilted a c u) t x - J (tilted a c v) t x ≤ (E c t - 1)*D t x := by
  have hF := H.tilted_bound hu
  have hG := K'.tilted_bound hv
  have hi := Ek_rate H.pos
  rw [J,J,← integral_sub (hF.back_integrable H.free hi ht x)
    (hG.back_integrable K'.free hi ht x)]
  have e : E c t - 1 = ∫ s in Ioc 0 t, E c s*k c s := by
    rw [← intervalIntegral.integral_of_le ht.le,(E_factor H.pos).integral ht.le,E_zero]
  rw [e,← integral_mul_const]
  apply integral_mono_ae ((hF.back_integrable H.free hi ht x).sub
    (hG.back_integrable K'.free hi ht x)) ((hi.set ht).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have h₁ := hF.bb H.free hs.1
  have h₂ := hG.bb K'.free hs.1
  have hl := P_mono (h₁.sub h₂) ((hD.bb hs.1).scale (E c s*k c s))
    (fun y => tilt_gap H K' hu hv hs.1 (hD.nonneg _ hs.1 y) (h s hs y)) (t-s) x
  rw [P_sub h₁ h₂,P_scale,hD.advance hs.1 hs.2] at hl
  exact hl

lemma compare_with (H : Cap a Q c) (K' : Cap a R c) (hu : Within Q u) (hv : Within R v)
    (hD : Free D) (hQR : ∀ t > 0, ∀ x, Q t x ≤ R t x + D t x)
    (hu' : ∀ t > 0, ∀ x, E c t*u t x ≤ Q t x + J (tilted a c u) t x)
    (hv' : ∀ t > 0, ∀ x, R t x + J (tilted a c v) t x ≤ E c t*v t x)
    (ht : 0 < t) (x : ℝ) : u t x - v t x ≤ D t x := by
  apply sub_nonpos.mp
  apply contract (u := fun r y => u r y-v r y-D r y) H.pos ht H.free.nonneg ?_ ?_ x
  · intro r hr y
    linarith [hu.le _ hr.1 y,hv.nn _ hr.1 y,hD.nonneg _ hr.1 y]
  intro b hb ih s hs y
  have h : ∀ r ∈ Ioc (0:ℝ) s, ∀ z, u r z-v r z ≤ D r z + b*Q r z := by
    intro r hr z
    linarith [ih r ⟨hr.1,hr.2.trans hs.2⟩ z]
  have hg := J_gap H K' hu hv (hD.add (H.free.scale hb)) hs.1 h y
  linarith [hu' _ hs.1 y,hv' _ hs.1 y,hQR _ hs.1 y]

lemma common_cap (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hR : Free R) :
    ∃ c, Cap a Q c ∧ Cap a R c := by
  obtain ⟨c,h⟩ := exists_cap ha (hQ.add hR)
  exact ⟨c,h.mono hQ (fun t ht x => le_add_of_nonneg_right (hR.nonneg t ht x)),
    h.mono hR (fun t ht x => le_add_of_nonneg_left (hQ.nonneg t ht x))⟩

theorem comparison (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hR : Free R)
    (hu : Mild a Q u) (hv : Mild a R v) (hD : Free D)
    (h : ∀ t > 0, ∀ x, Q t x ≤ R t x + D t x) (ht : 0 < t) (x) :
    u t x - v t x ≤ D t x := by
  obtain ⟨c,H,K'⟩ := common_cap ha hQ hR
  exact compare_with H K' hu.within hv.within hD h (fun _ hs y => (H.tilt hu _ hs y).le)
    (fun _ hs y => (K'.tilt hv _ hs y).ge) ht x

theorem monotone (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q) (hR : Free R)
    (hu : Mild a Q u) (hv : Mild a R v) (h : ∀ t > 0, ∀ x, Q t x ≤ R t x)
    (ht : 0 < t) (x) : u t x ≤ v t x := by
  exact sub_nonpos.mp (comparison ha hQ hR hu hv (Free.constant le_rfl)
    (fun _ hs y => by simpa using h _ hs y) ht x)

theorem unique (ha : a ∈ Ioo (1:ℝ) 2) (hQ : Free Q)
    (hu : Mild a Q u) (hv : Mild a Q v) (ht : 0 < t) : u t = v t :=
  funext fun x => le_antisymm (monotone ha hQ hQ hu hv (fun _ _ _ => le_rfl) ht x)
    (monotone ha hQ hQ hv hu (fun _ _ _ => le_rfl) ht x)

end StableHeat.Heat
