import checks.ZoomDensity

noncomputable section
namespace StableHeat.Restart
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open SPDE Poisson ProbabilityTheory Function Space
variable {a d s t r T h ξ z : ℝ} {μ η : State}
  {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {N : Noise a P ℱ} {X Y : Path Ω} {u v : Density Ω}
namespace Zoom
variable (D : Zoom a)
open Growth Sampling
variable {f g : ℝ → ℝ}

lemma time_ae (P : Measure Ω) :
    QuasiMeasurePreserving (Prod.map id D.clock) (P.prod (volume.restrict (Ioi (0:ℝ))))
      (P.prod (volume.restrict (Ioi (0:ℝ)))) := by
  refine ⟨(measurable_id.prodMap D.cclock.measurable).aemeasurable,?_⟩
  rw [←Measure.map_prod_map _ _ measurable_id D.cclock.measurable,Measure.map_id,
    D.clock_volume,Measure.prod_smul_right]
  refine Measure.AbsolutelyContinuous.smul_left ?_ _
  exact Measure.absolutelyContinuous_of_le (Measure.prod_mono le_rfl
    (Measure.restrict_mono_set _ (Ioi_subset_Ioi D.hS)))

lemma clock_cadlag {F : ℝ → State} (hf : IsCadlag F) : IsCadlag (F ∘ D.clock) := by
  constructor
  · intro t
    have ht : Tendsto D.clock (𝓝[>] t) (𝓝[>] D.clock t) :=
      tendsto_nhdsWithin_iff.mpr ⟨(D.cclock.tendsto _).mono_left nhdsWithin_le_nhds,
        mem_of_superset self_mem_nhdsWithin fun _ h => D.mono h⟩
    exact (hf.isRightContinuous _).tendsto.comp ht
  intro t
  have ht : Tendsto D.clock (𝓝[<] t) (𝓝[<] D.clock t) :=
    tendsto_nhdsWithin_iff.mpr ⟨(D.cclock.tendsto _).mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin fun _ h => D.mono h⟩
  exact ⟨_,(hf.tendsto_nhdsLT_leftLim _).comp ht⟩

omit m in
lemma cadlag {w : Ω} (hc : IsCadlag (fun t => X (max t 0) w)) :
    IsCadlag (fun t => D.path X (max t 0) w) := by
  have hh := clip_cadlag ((D.clock_cadlag hc).continuous_comp D.state_cont)
  simpa only [path,comp_apply,max_eq_left (D.clock_nn (le_max_right _ _))] using hh

lemma input (H : Input P ℱ X u T) (ht : D.clock 1 ≤ T) :
    Input P (D.filtration ℱ) (D.path X) (D.field u) 1 := by
  refine ⟨D.observed H.observed,H.cadlag.mono fun _ hw => D.cadlag hw,
    fun _ _ _ => mul_nonneg D.density_pos.le (H.nonneg _ _ _),D.predictable H.predictable,?_⟩
  filter_upwards [(D.time_ae P).ae H.represents] with p hp h
  exact D.represents (H.predictable.space _ _) (hp ((D.mono.monotone h).trans ht))

end Zoom

end StableHeat.Restart

#print axioms StableHeat.Restart.Zoom.time_ae
#print axioms StableHeat.Restart.Zoom.clock_cadlag
#print axioms StableHeat.Restart.Zoom.cadlag
#print axioms StableHeat.Restart.Zoom.input

