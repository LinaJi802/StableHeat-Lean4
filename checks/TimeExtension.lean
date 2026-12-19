import checks.TestExtension

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
variable {j : Side} {Q : Measure Record} {Z : Ω → Record}
open Joint Paper
variable {f g : ℝ → ℝ}
variable {k : ℕ} {n : ℕ → ℕ} {L : ℝ}

omit m in
lemma source_nested (a u' f w p) (ht : t ≤ T) :
    toll (source (Ω := Ω) a u' f 0 t w p) ≤ toll (source a u' f 0 T w p) := by
  by_cases hp : p.1 ∈ Ioc 0 t
  · simp only [source,shape,ite_eq_left hp,ite_eq_left (Ioc_subset_Ioc_right ht hp),le_refl]
  simp only [source,shape,ite_eq_right hp,toll,abs_zero,κ_zero]
  exact toll_nn _

omit m in
lemma time_limit {r : ℕ → ℝ} (hr : ∀ n, t ≤ r n) (hl : Tendsto r atTop (𝓝 t))
    (u : Density Ω) (a f w p) :
    Tendsto (fun n => source a u f 0 (r n) w p) atTop (𝓝 (source a u f 0 t w p)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hp : p.1 ≤ t
  · exact Eventually.of_forall fun n => by
      simp only [source,shape,mem_Ioc,hp,hp.trans (hr n)]
  filter_upwards [hl.eventually (gt_mem_nhds (not_le.mp hp))] with n hn
  simp only [source,shape,mem_Ioc,hp,not_le.mpr hn]

omit m in
lemma output_time_limit {r : ℕ → ℝ} (hr : ∀ n, t ≤ r n) (hl : Tendsto r atTop (𝓝 t))
    {w : Ω} (hw : IsCadlag (fun s => X (max s 0) w)) (hf : Test f) (ht : 0 ≤ t) :
    Tendsto (fun n => output X f 0 (r n) w) atTop (𝓝 (output X f 0 t w)) := by
  have hh := isRightContinuous_iff_continuousWithinAt_Ici.mp (output_cadlag hw hf).isRightContinuous t
  have h : Tendsto r atTop (𝓝[≥] t) := tendsto_nhdsWithin_iff.mpr
    ⟨hl,Eventually.of_forall hr⟩
  simpa only [comp_def,max_eq_left ht,max_eq_left (ht.trans (hr _))] using hh.tendsto.comp h

variable [IsProbabilityMeasure P]

theorem all_times (H : ProcessOn P ℱ μ X u T) (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f)
    (hh : ∀ q, LocalIntegral N 0 (sampleTime T q) (source a u f 0 (sampleTime T q))
      (output X f 0 (sampleTime T q))) : FromZeroTo N X u f T := by
  intro t ht hu
  obtain ⟨q,hq,hl⟩ := sample_limit ht hu
  refine earlier_endpoint (T := T) ?_ le_rfl ht hu (field_known _ _ _ H.predictable hf.meas)
    (fun _ _ h => ite_eq_right h)
  refine LocalIntegral.dominated (D := fun n => source a u f 0 (sampleTime T (q n)))
    (Z := fun n => output X f 0 (sampleTime T (q n))) (ht.trans hu)
    (fun n => (hh (q n)).extend (sample_le _ _)) (H.finite ha le_rfl hu hf) ?_ ?_ ?_
  · filter_upwards [(H.finite ha le_rfl le_rfl hf).finite] with w hw
    exact ⟨_,hw,fun n => ae_of_all _ fun p => source_nested a u f w p (sample_le _ _)⟩
  · exact ae_of_all _ fun w => ae_of_all _ fun p => time_limit hq hl u a f w p
  exact H.cadlag.mono fun _ hw => output_time_limit hq hl hw hf ht

end StableHeat.Restart

#print axioms StableHeat.Restart.source_nested
#print axioms StableHeat.Restart.time_limit
#print axioms StableHeat.Restart.output_time_limit
#print axioms StableHeat.Restart.all_times

