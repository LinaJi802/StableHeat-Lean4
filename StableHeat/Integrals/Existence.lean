import StableHeat.Integrals.Approximate

/-! The local compensated integral exists and every admissible approximation has the same limit. -/
noncomputable section
namespace StableHeat.Poisson
open Real Set MeasureTheory Filter Topology Function Joint
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {F : Field Ω} {N : Noise a P ℱ} {Z U : ℕ → Ω → ℝ} {D : ℕ → Field Ω}

variable [IsProbabilityMeasure P]

theorem Known.compensated (h : Known ℱ F) (N : Noise a P ℱ) (hs : 0 ≤ s) (ht : s ≤ t)
    (hi : ∀ᵐ w ∂P, Integrable (fun p => smallLarge (F w p)) (intensity a))
    (hu : ∀ w p, p.1 ∉ Ioc s t → F w p = 0) :
    ∃ X, ProbIntegral N s t F X ∧ Measurable[ℱ t] X ∧
      ∀ Y, ProbIntegral N s t F Y → X =ᵐ[P] Y := by
  have hf : FiniteAction P a F := ⟨h.meas,hi.mono fun w hw =>
    (smallLarge_int (f := F w) (h.meas.comp measurable_prodMk_left)).mp hw⟩
  obtain ⟨G,hg,hc⟩ := h.local_approximation hs ht hf hu
  choose Z U hz using fun n => (hg n).realize N
  obtain ⟨X,hx⟩ := Elementary.limit hz ht hf hc
  exact ⟨X,hx.prob ht,hx.adapted ht,fun _ hy => (hx.prob ht).unique hy ht⟩

theorem ProbIntegral.convergence {X : Ω → ℝ}
    (h : ProbIntegral N s t F X) (ht : s ≤ t)
    (hd : ∀ n, Plan a ℱ t s (D n))
    (hc : TendstoInMeasure P (fun n => discrepancy a (D n) F) atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n => payment N (D n)) atTop X := by
  choose V W hv using fun n => (hd n).realize N
  suffices hl : TendstoInMeasure P V atTop X from
    hl.congr_left (fun n => (hv n).payment_eq)
  have hm (n) : Measurable (V n) := ((hv n).adapted ht).1.mono (ℱ.le _) le_rfl
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hm n).aestronglyMeasurable)).mpr
  intro i hi
  obtain ⟨j,hj,hc'⟩ := (hc.comp hi.tendsto_atTop).exists_seq_tendsto_ae
  let k := i ∘ j
  have hh : ∀ᵐ w ∂P, Tendsto (fun n => charge a (D (k n)) F w) atTop (𝓝 0) := by
    filter_upwards [hc',ae_all_iff.mpr (fun n => (hv n).finiteAction.bounds h.toLocal.field)]
      with w hx hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
      (fun _ => charge_nn _ _ _ _) (fun _ => (hb _).1)
  obtain ⟨_,_,_,he,hu,hx⟩ := h.toLocal.approx
  obtain ⟨l,hl,hl'⟩ := Elementary.close he (D := _) (E := D ∘ k) (V := V ∘ k) (W := W ∘ k)
    (fun _ => hv _) ht hu hh h.toLocal.field hx
  obtain ⟨r,hr,hr'⟩ := strictMono_subseq_of_tendsto_atTop hl
  exact ⟨j ∘ (l ∘ r),hj.comp hr',hl'.mono (fun _ hw => hw.comp hr.tendsto_atTop)⟩

end StableHeat.Poisson
