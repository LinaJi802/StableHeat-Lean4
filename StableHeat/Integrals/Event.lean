import StableHeat.Integrals.Existence

/-!
# Locality of the compensated integral

The estimates here concern events in the ambient sigma-field. The event need
not be known at the left endpoint of the interval.
-/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {F : Field Ω} {N : Noise a P ℱ} {Z U : ℕ → Ω → ℝ} {D : ℕ → Field Ω}

variable [IsProbabilityMeasure P] {A : Set Ω} {X V : Ω → ℝ} {b : Prop} {ε : ℝ}

lemma Elementary.clip_event (hA : MeasurableSet A) (h : Elementary N b t s F X V) {K : ℝ}
    (hk : K ∈ Ioc (0:ℝ) 1) (he : 0 < ε) (ht : s ≤ t) :
    (∫ w, clipped (A.indicator X w) ∂P) ≤
      (4*ε + 2*(1+ε⁻¹)*K) + K⁻¹ * ∫ w, clipped (A.indicator V w) ∂P := by
  obtain ⟨G,Y,W,hg,hw,heq⟩ := h.truncate hk.1.le
  have hi := hg.centered.1.abs
  have hj := clip_int (P := P) (h.measurable.indicator hA)
  have hx := clip_int (P := P) (((h.adapted ht).1.mono (ℱ.le _) le_rfl).indicator hA)
  refine (integral_mono hx (hi.add ((hj.const_mul K⁻¹))) (fun w => ?_)).trans ?_
  · simp only [Pi.add_apply]
    by_cases hw' : w ∈ A
    swap
    · simp only [indicator_of_notMem hw',clipped,abs_zero,min_eq_right zero_le_one,mul_zero,add_zero]
      exact abs_nonneg _
    rw [indicator_of_mem hw',indicator_of_mem hw']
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

lemma Elementary.vanish_on {T : ℕ → ℝ} (hA : MeasurableSet A)
    (h : ∀ n, Elementary N b (T n) s (D n) (Z n) (U n))
    (ht : ∀ n, s ≤ T n) (hc : ∀ᵐ w ∂P, Tendsto (fun n => A.indicator (U n) w) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, Tendsto (fun n => A.indicator (Z (k n)) w) atTop (𝓝 0) := by
  apply clip_seq (Z := fun n => A.indicator (Z n))
    (fun n => (((h n).adapted (ht n)).1.mono (ℱ.le _) le_rfl).indicator hA)
  have hv := clip_expectation (Z := fun n => A.indicator (U n))
    (fun n => (h n).measurable.indicator hA) hc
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
  exact ((h n).clip_event hA hk he (ht n)).trans_lt hn

end StableHeat.Poisson
