import StableHeat.Integrals.Stopped
import StableHeat.Integrals.Extension

/-! One-sided limits on the rational skeleton and convergence from above. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Cross
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {I : ℝ → Ω → ℝ}

variable [IsProbabilityMeasure P]

theorem HasValues.sides (hi : HasValues N u f I) (h : Process P ℱ μ X u)
    (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f) :
    ∀ᵐ w ∂P, Sides (fun t => I t w) := by
  let _ := N.complete
  obtain ⟨τ,hτ⟩ := h.localization
  choose Y hy hY _ using fun n : ℕ =>
    h.stopped_value N ha hf hτ n le_rfl (Nat.cast_nonneg n)
  have hq (n : ℕ) : ∀ᵐ w ∂P, ∀ r ∈ rat, 0 ≤ r → r ≤ τ n w → I r w = P[Y n | ℱ r] w := by
    refine (ae_ball_iff (show rat.Countable from countable_range _)).mpr fun r _ => ?_
    by_cases hh : 0 ≤ r ∧ r ≤ (n:ℝ)
    · filter_upwards [hi.compare h ha hf hτ n (hy n) (hY n) hh.1 hh.2] with w hw
      exact fun _ => hw
    exact ae_of_all _ fun w h₀ hr => False.elim (hh ⟨h₀,hr.trans (hτ.bounds n w).2⟩)
  filter_upwards [hτ.exhaust,ae_all_iff.mpr hq,
    ae_all_iff.mpr (fun n => conditional_sides ℱ (hY n))] with w he hw hs
  intro l hne t ht hl hd
  obtain ⟨n,hn⟩ := (he.eventually (eventually_gt_atTop t)).exists
  obtain ⟨y,hy'⟩ := hs n l t ht hl hd
  refine ⟨y,hy'.congr' ?_⟩
  filter_upwards [hd,hl.1 (ge_mem_nhds hn)] with r hr hr'
  exact (hw n _ hr.1 hr.2 hr').symm

omit [IsProbabilityMeasure P] in
lemma HasValues.shrink (hi : HasValues N u f I) (ht : 0 ≤ t)
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 t))
    (hb : ∀ n, q n ≤ t+1) :
    ∀ᵐ w ∂P, Tendsto (fun n => charge a (source a u f t (q n)) (fun _ _ => 0) w)
      atTop (𝓝 0) := by
  have hh := (hi (t+1) (by linarith)).field
  filter_upwards [hh.finite] with w hw
  let G := fun n p => toll (source a u f t (q n) w p)
  have hm n : Measurable (G n) := by
    refine toll_cont.measurable.comp ?_
    have he : source a u f t (q n) w = fun p : Mark =>
        if p.1 ∈ Ioc t (q n) then source a u f 0 (t+1) w p else 0 := by
      ext p
      unfold source shape
      split_ifs with h h'
      · rfl
      · exact (h' ⟨ht.trans_lt h.1,h.2.trans (hb n)⟩).elim
      · rfl
    rw [he]
    exact Measurable.ite (measurable_fst measurableSet_Ioc) (hh.at_mark w) measurable_const
  have hl : Tendsto (fun n => ∫ p, G n p ∂intensity a) atTop (𝓝 (∫ _ : Mark,
      (0:ℝ) ∂intensity a)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable) hw
      (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · rw [Real.norm_eq_abs,abs_of_nonneg (toll_nn _)]
      by_cases hp : p.1 ∈ Ioc t (q n)
      · have hp' : p.1 ∈ Ioc 0 (t+1) := ⟨ht.trans_lt hp.1,hp.2.trans (hb n)⟩
        simp only [source,shape,ite_eq_left hp,ite_eq_left hp',le_refl]
      · simp only [source,shape,ite_eq_right hp,show toll 0 = 0 by simp [toll]]
        exact toll_nn _
    · apply tendsto_const_nhds.congr'
      by_cases hp : t < p.1
      · filter_upwards [hq.eventually (gt_mem_nhds hp)] with n hn
        simp [G,source,shape,not_le.mpr (show q n < p.1 from hn),toll]
      · exact Eventually.of_forall fun n => by simp [G,source,shape,hp,toll]
  simpa only [charge,sub_zero,G,integral_zero] using hl

end StableHeat.Paper
