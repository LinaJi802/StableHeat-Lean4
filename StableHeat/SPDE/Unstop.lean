import StableHeat.SPDE.Backward

/-! Removing localization for the backward Laplace transform. -/
noncomputable section
namespace StableHeat.SPDE
open Set MeasureTheory Real Filter Topology Poisson
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t T : ℝ} {N : Noise a P ℱ} {X : Path Ω} {μ : State}
  {u : Density Ω} {f : Surface} {φ : ℝ → ℝ}

def transform (φ : ℝ → ℝ) (μ : State) := exp (-eval μ φ)

lemma eval_meas_nn (hm : Measurable φ) (hn : ∀ x, 0 ≤ φ x) :
    Measurable (fun μ : State => eval μ φ) := by
  have h (μ : State) : eval μ φ =
      (∫⁻ y, ENNReal.ofReal (φ y) ∂(μ : Measure ℝ)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hm.aestronglyMeasurable
  simp_rw [h]
  exact ((Measure.measurable_lintegral hm.ennreal_ofReal).comp measurable_subtypeVal).ennreal_toReal

lemma transform_meas (hm : Measurable φ) (hn : ∀ x, 0 ≤ φ x) :
    Measurable (transform φ) :=
  (eval_meas_nn hm hn).neg.exp

lemma transform_bound (hp : ∀ x, 0 ≤ φ x) (μ : State) : ‖transform φ μ‖ ≤ 1 := by
  rw [transform,Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (eval_nn μ hp)

lemma Segment.transform_integrable (h : Segment N μ X u t) (ht : 0 ≤ t)
    (hm : Measurable φ) (hn : ∀ x, 0 ≤ φ x) :
    Integrable (fun ω => transform φ (X t ω)) P :=
  .of_bound ((transform_meas hm hn).comp
    ((h.adapted t ht).mono (ℱ.le _) le_rfl)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => transform_bound hn _)

theorem Segment.backward_laplace (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hf : Backward a T f) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, transform (f t) (X t ω) ∂P) = ∫ ω in A, transform (f s) (X s ω) ∂P := by
  obtain ⟨τ,hl,he⟩ := h.equation
  have h₀ : s ∈ Icc (0:ℝ) T := ⟨hs,hst.trans ht⟩
  let F := fun ω => transform (f s) (X s ω)
  have hm : Measurable[ℱ s] F :=
    (transform_meas (hf.base.space _ h₀).measurable (hf.nonneg _ h₀)).comp (h.adapted _ hs)
  let B := fun n => A ∩ {ω | s ≤ τ n ω}
  have hb (n) : MeasurableSet[ℱ s] (B n) := by
    have hv := ((hl.stopping n).measurableSet_lt s).compl
    exact hA.inter (by simpa only [Set.compl_ofPred,not_lt,WithTop.coe_le_coe] using hv)
  let Y := fun n ω => exp (-endpoint (path X ω) (τ n ω) f s t)
  let Z := fun n ω => (B n).indicator F ω * Y n ω
  have hy n : UnitMean P (ℱ s) (Y n) := h.backward ha hl he n hf hs hst ht
  have hz (n) : (∫ ω, Z n ω ∂P) = ∫ ω, (B n).indicator F ω ∂P :=
    (hy n).average (ℱ.le _) (hm.indicator (hb n))
  have hZ (n ω) (hω : ω ∈ B n) :
      Z n ω = transform (f (min t (τ n ω))) (X (min t (τ n ω)) ω) := by
    simp only [Z,indicator_of_mem hω,Y,F,endpoint,path,transform,min_eq_left (show s ≤ τ n ω from hω.2),← exp_add]
    congr 1
    ring
  have ht₁ : Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop
      (𝓝 (∫ ω, A.indicator (fun w => transform (f t) (X t w)) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hm.indicator (hb n)).mono (ℱ.le _) le_rfl).aestronglyMeasurable.mul
        (hy n).integrable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => ?_) ?_
    · by_cases hω : ω ∈ B n
      · rw [hZ n ω hω]
        exact transform_bound (hf.nonneg _
          ⟨le_min (hs.trans hst) (hl.bounds _ _).1,(min_le_left _ _).trans ht⟩) _
      · simp [Z,hω]
    · filter_upwards [hl.exhaust] with ω hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw.eventually (eventually_ge_atTop t)] with n hn
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω,hZ n ω ⟨hω,hst.trans hn⟩,min_eq_left hn]
      · simp [Z,B,hω]
  have ht₂ : Tendsto (fun n => ∫ ω, (B n).indicator F ω ∂P) atTop
      (𝓝 (∫ ω, A.indicator F ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hm.indicator (hb n)).mono (ℱ.le _) le_rfl).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun ω => ?_) ?_
    · by_cases hω : ω ∈ B n
      · rw [indicator_of_mem hω]; exact transform_bound (hf.nonneg _ h₀) _
      · simp [hω]
    · filter_upwards [hl.exhaust] with ω hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw.eventually (eventually_ge_atTop s)] with n hn
      by_cases hω : ω ∈ A
      · exact (indicator_of_mem hω _).trans (indicator_of_mem (show ω ∈ B n from ⟨hω,hn⟩) _).symm
      · simp [B,hω]
  rw [← integral_indicator (ℱ.le _ _ hA),← integral_indicator (ℱ.le _ _ hA)]
  exact tendsto_nhds_unique (ht₁.congr' (.of_forall hz)) ht₂

lemma Solution.transform_integrable (h : Solution N μ X u) (ht : 0 ≤ t)
    (hm : Measurable φ) (hn : ∀ x, 0 ≤ φ x) :
    Integrable (fun ω => transform φ (X t ω)) P :=
  (h.segment t).transform_integrable ht hm hn

end StableHeat.SPDE
