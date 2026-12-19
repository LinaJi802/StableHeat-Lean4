import StableHeat.Picard.Expansion

/-! Weak càdlàg paths on every bounded horizon. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

lemma beam_cont (a d μ) {w : ℝ} (hw : 0 ≤ w) :
    Continuous fun t => beam a d μ w (max t 0) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hf : BB f := ⟨f.continuous.measurable,‖f‖,fun x => by
    rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x⟩
  have hc : Continuous fun s => eval μ (P s f) :=
    continuous_of_dominated (F := fun s y => P s f y) (bound := fun _ => ‖f‖)
      (fun s => (P_meas hf.meas s).aestronglyMeasurable)
      (fun s => ae_of_all _ fun y => by
        rw [Real.norm_eq_abs]
        exact P_bound (fun x => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x) s y)
      (integrable_const _) (ae_of_all _ fun y => P_time hf f.continuous y)
  change Tendsto (fun r => eval (beam a d μ w (max r 0)) f) (𝓝 t)
    (𝓝 (eval (beam a d μ w (max t 0)) f))
  simp_rw [beam_eval hw _ _ _ (le_max_right _ _) hf]
  exact (Continuous.mul (by unfold fade; fun_prop) (hc.comp (by fun_prop))).tendsto _

lemma cad_step {E : Type*} [TopologicalSpace E] {F : ℝ → E}
    (hf : Continuous F) (b : E) (s : ℝ) :
    IsCadlag (fun t => if s ≤ t then F t else b) := by
  constructor
  · intro r
    change Tendsto _ _ (𝓝 (if s ≤ r then F r else b))
    by_cases hr : s ≤ r
    · rw [ite_eq_left hr]
      refine (hf.continuousWithinAt.tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_left (hr.trans (le_of_lt ht))).symm
    · rw [ite_eq_right hr]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_of_not_ge hr))] with t ht
      exact (ite_eq_right (not_le.mpr ht)).symm
  · intro r
    by_cases hr : s < r
    · refine ⟨F r,hf.continuousWithinAt.tendsto.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr)] with t ht
      exact (ite_eq_left (le_of_lt ht)).symm
    · refine ⟨b,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (ite_eq_right (not_le.mpr ((show t < r from ht).trans_le (le_of_not_gt hr)))).symm

lemma cad_source (a d μ ω) (hp : 0 < p.1) :
    IsCadlag (fun t => source a d μ ω p (max t 0)) := by
  have h := (beam_cont a d (atom p.2.1) (size_nn a d μ ω p)).comp
    (show Continuous fun r : ℝ => r-p.1 by fun_prop)
  convert cad_step h 0 p.1 using 1
  funext t
  simp only [source,Function.comp_apply]
  by_cases ht : p.1 ≤ t
  · simp [ht,max_eq_left (hp.le.trans ht)]
  · simp [ht,not_le.mpr (max_lt (lt_of_not_ge ht) hp)]

lemma cad_sum {E ι : Type*} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    {I : Finset ι} {F : ι → ℝ → E} (h : ∀ i ∈ I, IsCadlag (F i)) :
    IsCadlag (fun t => ∑ i ∈ I, F i t) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma cad_local {E : Type*} [TopologicalSpace E] {F : ℝ → E}
    (h : ∀ t, ∃ G, IsCadlag G ∧ G =ᶠ[𝓝 t] F) : IsCadlag F := by
  constructor
  · intro t
    obtain ⟨G,hg,he⟩ := h t
    exact (hg.isRightContinuous t).congr_of_eventuallyEq (he.symm.filter_mono nhdsWithin_le_nhds)
      he.eq_of_nhds.symm
  · intro t
    obtain ⟨G,hg,he⟩ := h t
    obtain ⟨x,hx⟩ := hg.tendsto_nhdsLT t
    exact ⟨x,hx.congr' (he.filter_mono nhdsWithin_le_nhds)⟩

lemma Good.cadlag (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) :
    IsCadlag (fun t => state a d μ (max t 0) ω) := by
  refine cad_local fun t => ?_
  let b := max t 0 + 1
  have hc := cad_sum (I := h.points b) (F := fun p t => source a d μ ω p (max t 0))
    (fun p hp => cad_source _ _ _ _ (h.supported hp).1)
  refine ⟨_,(beam_cont a d μ zero_le_one).isCadlag.add hc,?_⟩
  filter_upwards [gt_mem_nhds (show t < b from (le_max_left _ _).trans_lt
    (lt_add_one _))] with r hr
  exact (h.expansion ha hd (max_le (le_of_lt hr)
    ((le_max_right _ _).trans (lt_add_one _).le))).symm

end StableHeat.Cut
