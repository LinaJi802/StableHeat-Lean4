import StableHeat.Paper.Capped

/-! Local continuity of compensated elementary integrals by truncating their predictable cost. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}
variable [IsProbabilityMeasure P]

lemma Elementary.clip_estimate (h : Elementary N b t s F X V) {K : ℝ}
    (hk : K ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (ht : s ≤ t) :
    (∫ w, clipped (X w) ∂P) ≤
      (4*ε + 2*(1+ε⁻¹)*K) + K⁻¹ * ∫ w, clipped (V w) ∂P := by
  obtain ⟨G,Y,W,hg,hw,heq⟩ := h.truncate hk.1.le
  have hi := hg.centered.1.abs
  have hj := clip_int (P := P) h.measurable
  have hx := clip_int (P := P) ((h.adapted ht).1.mono (ℱ.le _) le_rfl)
  refine (integral_mono hx (hi.add ((hj.const_mul K⁻¹))) (fun w => ?_)).trans ?_
  · simp only [Pi.add_apply]
    rcases le_or_gt (V w) K with h₁|h₁
    · rw [(heq w h₁).1]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right
        (mul_nonneg (inv_nonneg.mpr hk.1.le) (clipped_nn _)))
    · refine (clipped_le _).trans ((show 1 ≤ K⁻¹ * clipped (V w) from ?_).trans
        (le_add_of_nonneg_left (abs_nonneg _)))
      exact (inv_mul_cancel₀ hk.1.ne').symm.trans_le (mul_le_mul_of_nonneg_left
        (le_min hk.2 (h₁.le.trans (le_abs_self _))) (inv_nonneg.mpr hk.1.le))
  rw [integral_add' hi (hj.const_mul _),integral_const_mul]
  refine add_le_add_left ((hg.L1 he).trans ?_) _
  have hv : (∫ w, W w ∂P) ≤ K := by
    simpa using integral_mono hg.action_integrable (integrable_const K) hw
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity))

lemma Elementary.vanish (h : ∀ n, Elementary N b t s (D n) (Z n) (U n))
    (ht : s ≤ t) (hc : ∀ᵐ w ∂P, Tendsto (fun n => U n w) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, Tendsto (fun n => Z (k n) w) atTop (𝓝 0) := by
  apply clip_seq (fun n => ((h n).adapted ht).1.mono (ℱ.le _) le_rfl)
  have hv := clip_expectation (fun n => (h n).measurable) hc
  rw [tendsto_order]
  refine ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le
    (integral_nonneg fun _ => clipped_nn _),fun x hx => ?_⟩
  let e := x/16
  let K := min 1 (x/(8*(1+e⁻¹)))
  have he : 0 < e := by unfold e; positivity
  have hk : K ∈ Ioc (0:ℝ) 1 := ⟨by unfold K; positivity,min_le_left _ _⟩
  have hp : 4*e+2*(1+e⁻¹)*K < x := by
    have hq := (le_div_iff₀ (by positivity : 0 < 8*(1+e⁻¹))).mp
      (show K ≤ x/(8*(1+e⁻¹)) from min_le_right _ _)
    linarith only [hq,show 4*e=x/4 by unfold e; ring,hx]
  have hh := (hv.const_mul K⁻¹).const_add (4*e+2*(1+e⁻¹)*K)
  rw [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hp)] with n hn
  exact ((h n).clip_estimate hk he ht).trans_lt hn

lemma Elementary.close (h : ∀ n, Elementary N False t s (D n) (Z n) (U n))
    {V W : ℕ → Ω → ℝ} (g : ∀ n, Elementary N b t s (E n) (V n) (W n))
    (ht : s ≤ t) (hd : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D n) F w) atTop (𝓝 0))
    (hg : ∀ᵐ w ∂P, Tendsto (fun n => charge a (E n) F w) atTop (𝓝 0))
    (hf : FiniteAction P a F) (hx : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (X w))) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, Tendsto (fun n => V (k n) w) atTop (𝓝 (X w)) := by
  choose Y R hy hr using fun n => (h n).add (g n).neg
  have hh : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (𝓝 0) := by
    filter_upwards [hd,hg,ae_all_iff.mpr fun n =>
      charge_tri (h n).finiteAction hf (g n).finiteAction] with w hu hv hb
    have hu' := (hu.add hv).const_mul 4
    rw [add_zero,mul_zero] at hu'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu'
      (fun n => (hy n).nn _) (fun n => ?_)
    rw [← ((hy n).properties w).2.2.2,charge_flip a (E n) F]
    exact hb n
  obtain ⟨k,hk,hk'⟩ := Elementary.vanish hy ht hh
  refine ⟨k,hk,?_⟩
  filter_upwards [hx,hk',ae_all_iff.mpr hr] with w hu hv he
  have hl := (hu.comp hk).sub hv
  rw [sub_zero] at hl
  exact hl.congr' (Eventually.of_forall fun n => by
    rw [comp_apply,he]; ring)

end StableHeat.Poisson

