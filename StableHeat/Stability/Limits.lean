import StableHeat.Stability.Lower

/-! Two deterministic limits. Smoothing controls varying initial data. The prediction error vanishes since α is strictly below 2. -/
noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}


open Jump

lemma spread_state (a s : ℝ) : Continuous (fun μ => spread a μ s s) := by
  have he (μ : State) : (μ : Measure ℝ).real univ = mass μ := by
    rw [measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal,mass]
  simp_rw [spread,ceiling,he]
  have := mass_cont
  fun_prop

lemma initial_spread (ha : a ∈ Ioo (1:ℝ) 2) (μ) :
    Tendsto (fun s => spread a μ s s) (𝓝[>] 0) (𝓝 0) := by
  let c := Both.cap a * ((μ : Measure ℝ).real univ * Form.Z) / drain a
  have hu : 0 < drain a - 1/2 := by unfold drain; linarith [ha.2]
  have he : Continuous fun s : ℝ => c*s^(drain a - 1/2) := by fun_prop
  have hl := (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [zero_rpow hu.ne',mul_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [rpow_sub (show 0 < s from hs),← sqrt_eq_rpow]
  unfold c spread ceiling
  ring

lemma heatOverlap_lim {m : ℕ → State} (hu : Tendsto m atTop (𝓝 μ))
    (hs : 0 < s) (hf : BB f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    Tendsto (fun n => heatOverlap f s μ (m n)) atTop (𝓝 (eval μ (P s f))) := by
  rw [← Physical.state_dual μ hs hf]
  refine tendsto_integral_of_dominated_convergence (fun x => f x * ceiling μ s)
    (fun n => hi.aestronglyMeasurable.mul ((Joint.M_space hs μ).min
      (Joint.M_space hs (m n))).aestronglyMeasurable) (hi.mul_const _)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · rw [norm_mul,norm_eq_abs,abs_of_nonneg (hn x)]
    exact mul_le_mul_of_nonneg_left (min_M_bound hs μ _ x) (hn x)
  · have he := (tendsto_const_nhds (x := M s x μ)).min (((Joint.M_cont hs x).tendsto _).comp hu)
    rw [min_self] at he
    exact he.const_mul _

lemma heat_at_zero (μ : State) (hf : BB f) (hc : Continuous f) :
    Tendsto (fun t => eval μ (P t f)) (𝓝[>] 0) (𝓝 (eval μ f)) := by
  obtain ⟨B,hB⟩ := hf.bound
  have hu : Continuous fun s => eval μ (P s f) :=
    continuous_of_dominated (F := fun s y => P s f y) (bound := fun _ => B)
      (fun s => (P_meas hf.meas s).aestronglyMeasurable)
      (fun s => ae_of_all _ fun y => by rw [norm_eq_abs]; exact P_bound hB s y)
      (integrable_const _) (ae_of_all _ fun y => P_time hf hc y)
  simpa using (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

lemma weight_large (μ : State) (hr : r < mass μ) :
    ∃ f : ℝ → ℝ, BB f ∧ Continuous f ∧ Integrable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ x, f x ≤ 1) ∧ r < eval μ f := by
  obtain ⟨n,hn⟩ := ((Joint.outside_small (μ : Measure ℝ)).eventually
    (gt_mem_nhds (sub_pos.mpr hr))).exists
  let f := fun x => 1-Joint.outside n x
  have hc : Continuous f := continuous_const.sub (Joint.outside_cont _)
  have hf (x) : 0 ≤ f x := sub_nonneg.mpr (Joint.outside_le _ _)
  have hg (x) : f x ≤ 1 := sub_le_self _ (Joint.outside_nn _ _)
  refine ⟨f,BB.of_nonneg hc.measurable hf hg,hc,?_,hf,hg,?_⟩
  · let b := (n:ℝ)+1
    have he : (Icc (-b) b).indicator f = f := by
      funext x
      by_cases hx : x ∈ Icc (-b) b
      · exact indicator_of_mem hx _
      rw [indicator_of_notMem hx]
      have hh := lt_of_not_ge (mt abs_le.mp hx)
      have hu : 1 ≤ max (|x|-(n:ℝ)) 0 := le_max_of_le_left (by unfold b at hh; linarith)
      rw [show f x = _ from rfl]
      simp [f,Joint.outside,min_eq_right hu]
    exact he ▸ (hc.integrableOn_Icc (a := -b) (b := b)).integrable_indicator measurableSet_Icc
  · change r < ∫ x, 1-Joint.outside n x ∂(μ : Measure ℝ)
    rw [integral_sub (integrable_const _) (Joint.outside_bb n).integrable,
      show (∫ _ : ℝ, (1:ℝ) ∂(μ : Measure ℝ)) = mass μ from eval_one μ]
    linarith

end StableHeat.Cut
