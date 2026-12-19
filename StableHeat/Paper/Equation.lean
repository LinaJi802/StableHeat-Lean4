import StableHeat.Paper.Grid

/-! Definition 1.1 using a càdlàg version of the ordinary local compensated integral. The null set may depend on the test function. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t r C : ℝ} {X Y : Path Ω} {u v : Density Ω} {N : Noise a P ℱ} {μ : State}
  {σ : Ω → ℝ} {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ}


/-- On every deterministic interval (0,t] the value of the process is
the limit in probability of compensated predictable elementary integrals. -/
def IntegralProcess (N : Noise a P ℱ) (u : Density Ω) (f : ℝ → ℝ) (I : ℝ → Ω → ℝ) :=
  (∀ᵐ w ∂P, IsCadlag (fun t => I (max t 0) w)) ∧
  ∀ t ≥ 0, ProbIntegral N 0 t
    (fun w p => if p.1 ∈ Ioc 0 t then f p.2.1 * u p.1 w p.2.1 ^ (1/a) * p.2.2 else 0)
    (I t)

/-- A solution in the process formulation of the paper. -/
structure WeakSolution (N : Noise a P ℱ) (μ : State) (X : Path Ω) (u : Density Ω) : Prop
    extends Process P ℱ μ X u where
  equation : ∀ f, Test f → ∃ I, IntegralProcess N u f I ∧
    ∀ᵐ w ∂P, ∀ t ≥ 0, eval (X t w) f =
      eval μ f + (1/2:ℝ) * (∫ r in Ioc (0:ℝ) t, eval (X r w) (deriv (deriv f))) + I t w

omit m in
lemma drift_continuous {w : Ω} (hc : IsCadlag (fun t => X (max t 0) w)) (hf : Test f) :
    Continuous (fun t => drift X f w 0 (max t 0)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let T := max t 0 + 1
  have ht : max t 0 < T := lt_add_one _
  have hu : Tendsto (fun v : ℝ => max v 0) (𝓝 t) (𝓝[Icc 0 T] (max t 0)) := by
    have hl := (continuous_id.max (continuous_const (y := (0:ℝ)))).continuousAt (x := t)
    exact tendsto_nhdsWithin_iff.mpr ⟨hl,(hl.tendsto.eventually (ge_mem_nhds ht)).mono
      fun _ hv => ⟨le_max_right _ _,hv⟩⟩
  have hi := intervalIntegral.continuousOn_primitive
    ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr (along hf.eval_lap_cont hc le_rfl T))
  exact (((hi (max t 0) ⟨le_max_right _ _,ht.le⟩).tendsto.comp hu).const_mul (1/2:ℝ))

omit m in
lemma output_cadlag {w : Ω} (hc : IsCadlag (fun t => X (max t 0) w)) (hf : Test f) :
    IsCadlag (fun t => output X f 0 (max t 0) w) :=
  ((hc.continuous_comp hf.eval_cont).sub (IsCadlag.const (c := eval (X 0 w) f))).sub
    (drift_continuous hc hf).isCadlag

lemma WeakSolution.from_zero (h : WeakSolution N μ X u) (hf : Test f) :
    FromZero N X u f := by
  obtain ⟨I,hi,he⟩ := h.equation f hf
  intro t ht
  apply (hi.2 t ht).toLocal.congr
  filter_upwards [he,h.initial] with w hw hu
  unfold output drift lap
  rw [hw t ht,hu]
  ring

variable [IsProbabilityMeasure P]

theorem WeakSolution.solution (h : WeakSolution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) :
    Solution N μ X u := by
  let _ := N.complete
  obtain ⟨τ,hτ⟩ := h.toProcess.localization
  exact ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,h.represents,τ,hτ,
    fun n _ hf _ hs _ ht => (h.from_zero hf).stopped hf h.toProcess ha hτ n hs ht⟩

theorem from_localization (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (hf : Test f) :
    FromZero N X u f := by
  have H : Process P ℱ μ X u :=
    ⟨h.adapted,h.cadlag,h.initial,h.nonneg,h.predictable,h.represents⟩
  obtain ⟨τ,hτ,he⟩ := h.equation
  intro t ht
  have hh n := (he n f hf 0 le_rfl t ht).localIntegral
    (stopped_known 0 t a h.predictable hf.meas (hτ.stopping n)).meas
  refine LocalIntegral.closed ht hh (H.finite ha le_rfl t hf) ?_ ?_
  · filter_upwards [hτ.exhaust] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (eventually_ge_atTop t)] with n hn
    change t ≤ τ n w at hn
    simp only [charge,integrand,min_eq_left hn,min_eq_left (ht.trans hn),source,shape,
      panel,Dynkin.root,sub_self,toll,abs_zero,κ_zero,integral_zero]
  · filter_upwards [hτ.exhaust] with w hw
    apply tendsto_const_nhds.congr'
    filter_upwards [hw.eventually (eventually_ge_atTop t)] with n hn
    change t ≤ τ n w at hn
    simp only [innovation,min_eq_left hn,min_eq_left (ht.trans hn),output]

theorem weakSolution_iff (ha : a ∈ Ioo (1:ℝ) 2) :
    WeakSolution N μ X u ↔ Solution N μ X u := by
  refine ⟨fun h => h.solution ha,fun h => ⟨⟨h.adapted,h.cadlag,h.initial,h.nonneg,
    h.predictable,h.represents⟩,?_⟩⟩
  intro f hf
  refine ⟨fun t => output X f 0 t,⟨h.cadlag.mono fun _ hw => output_cadlag hw hf,
    fun t ht => (from_localization h ha hf t ht).prob ht⟩,?_⟩
  filter_upwards [h.initial] with w hw
  intro t _
  unfold output drift lap
  rw [hw]
  ring

end StableHeat.Paper

