import checks.KernelError
import StableHeat.Atoms.Flow
import StableHeat.Tight.Point

noncomputable section
open Set Filter Topology Real MeasureTheory ProbabilityTheory
namespace StableHeat.Cut.Laplace
open SPDE Cloud Heat Levy

variable {a d T L t b x : ℝ} {μ : State} {ω : World} {p : Mark}
  {F G : ℝ → ℝ → ℝ}


/-- A final interval free of effective marks, with the terminal time left open. -/
lemma final_interval (hw : Good a d μ ω) (hT : 0 < T) :
    ∃ s ∈ Ico 0 T, ∀ p ∈ hw.points T, p.1 < T → p.1 ≤ s := by
  let S := (hw.points T).filter fun p => p.1 < T
  by_cases h : S.Nonempty
  · obtain ⟨q,hq,hm⟩ := Finset.exists_max_image S (fun p => p.1) h
    obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hq
    exact ⟨q.1,⟨(hw.supported hu).1.le,hv⟩,fun p hp ht =>
      hm p (Finset.mem_filter.mpr ⟨hp,ht⟩)⟩
  · exact ⟨0,⟨le_rfl,hT⟩,fun p hp ht => (h ⟨p,Finset.mem_filter.mpr ⟨hp,ht⟩⟩).elim⟩

lemma density_regular (ha : 0 < a) (hd : 0 ≤ d) (hw : Good a d μ ω)
    (hT : 0 < T) : Data (density a d μ T ω) ∧ Continuous (density a d μ T ω) := by
  obtain ⟨s,hs,he⟩ := final_interval hw hT
  have h := sub_pos.mpr hs.2
  have hu := hw.density_flow ha hd hs.1 hs.2 he
  have hm := Joint.M_space h (state a d μ s ω)
  have hf : Data (fun x => M (T-s) x (state a d μ s ω)) :=
    ⟨BB.of_nonneg hm.measurable (fun _ => M_nn h _ _) (M_ceiling _ h le_rfl),
      fun _ => M_nn h _ _⟩
  rw [funext hu]
  exact ⟨hf.scale (fade_pos a d _).le,continuous_const.mul hm⟩

/-- For each positive deterministic age the canonical density is recovered at
every location on a single probability-one event. -/
theorem all_points (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 < T) :
    ∀ᵐ ω ∂base a, ∀ x, Tendsto (fun n => M (mesh n) x (state a d μ T ω))
      atTop (𝓝 (density a d μ T ω x)) := by
  filter_upwards [good ha hd μ,represents_at ha hd μ hT] with ω hw he x
  obtain ⟨hf,hc⟩ := density_regular (zero_lt_one.trans ha.1) hd.le hw hT
  simp_rw [M_density hf.meas hf.nn he (mesh_pos _)]
  have h := (P_time hf.toBB hc x).continuousAt.tendsto.comp
    (mesh_limit.mono_right nhdsWithin_le_nhds)
  simpa only [Function.comp_def,P_zero] using! h

theorem at_point (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (μ) (hT : 0 < T) (x : ℝ) :
    DensityPoint (base a) (state a d μ) (density a d μ) T x :=
  ⟨hT,(all_points ha hd μ hT).mono fun _ h => h x⟩

end StableHeat.Cut.Laplace

#print axioms StableHeat.Cut.Laplace.all_points

