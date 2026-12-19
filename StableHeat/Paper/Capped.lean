import StableHeat.Paper.Integral

/-! Extracting almost sure convergence from bounded first moments. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r ε : ℝ} {F G H : Field Ω} {b : Prop} {N : Noise a P ℱ}
  {X Y V W : Ω → ℝ} {Z U : ℕ → Ω → ℝ} {D E : ℕ → Field Ω}


def clipped (x : ℝ) := min 1 |x|

lemma clipped_nn (x) : 0 ≤ clipped x := le_min zero_le_one (abs_nonneg _)
lemma clipped_le (x) : clipped x ≤ 1 := min_le_left _ _
lemma clipped_cont : Continuous clipped := by unfold clipped; fun_prop

lemma clipped_zero {v : ℕ → ℝ} (h : Tendsto (fun n => clipped (v n)) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  filter_upwards [h.eventually (gt_mem_nhds (lt_min zero_lt_one hδ))] with n hn
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun hx => hn.not_ge (min_le_min le_rfl hx)

variable [IsProbabilityMeasure P]

lemma clip_int (hx : Measurable X) : Integrable (fun w => clipped (X w)) P :=
  Integrable.of_bound (clipped_cont.measurable.comp hx).aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [norm_eq_abs,abs_of_nonneg (clipped_nn _)]
      exact clipped_le _)

lemma clip_expectation (hz : ∀ n, Measurable (Z n))
    (hl : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, clipped (Z n w) ∂P) atTop (𝓝 0) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun n w => clipped (Z n w)) (f := fun _ => clipped 0)
    (fun _ => (1:ℝ)) (fun n => (clip_int (P := P) (hz n)).aestronglyMeasurable)
    (integrable_const _) (fun _ => ae_of_all _ fun _ => by
      rw [norm_eq_abs,abs_of_nonneg (clipped_nn _)]
      exact clipped_le _)
    (hl.mono fun _ hw => clipped_cont.continuousAt.tendsto.comp hw)
  simpa only [clipped,abs_zero,min_eq_right zero_le_one,integral_zero] using hh

lemma clip_bound (hz : ∀ n, Measurable (Z n))
    (hl : Tendsto (fun n => ∫ w, clipped (Z n w) ∂P) atTop (𝓝 0))
    (k : ℕ) : ∀ᶠ n in atTop,
      (∫⁻ w, ENNReal.ofReal (clipped (Z n w)) ∂P) ≤ dime k := by
  obtain ⟨r,hr,hd⟩ := small_real (dime_pos k)
  filter_upwards [hl.eventually (ge_mem_nhds hr)] with n hn
  exact (show Budget P (fun w => clipped (Z n w)) r from
    ⟨ae_of_all _ fun _ => clipped_nn _,clip_int (hz n),hn⟩).cap.trans hd

omit [IsProbabilityMeasure P] in
lemma clip_ae (hz : ∀ n, Measurable (Z n))
    (hb : ∀ n, (∫⁻ w, ENNReal.ofReal (clipped (Z n w)) ∂P) ≤ dime n) :
    ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 0) := by
  obtain ⟨_,_,he⟩ := series (μ := P) (F := fun n w => clipped (Z n w))
    (fun n => clipped_cont.measurable.comp (hz n)) (fun _ _ => clipped_nn _) hb
  exact he.mono fun _ hw => clipped_zero hw.2

lemma clip_seq (hz : ∀ n, Measurable (Z n))
    (hl : Tendsto (fun n => ∫ w, clipped (Z n w) ∂P) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᵐ w ∂P, Tendsto (fun n => Z (k n) w) atTop (𝓝 0) := by
  choose k hk hb using fun n => ((eventually_ge_atTop n).and (clip_bound hz hl n)).exists
  exact ⟨k,tendsto_atTop_mono hk tendsto_id,clip_ae (Z := Z ∘ k) (fun _ => hz _) hb⟩

end StableHeat.Poisson

