import checks.SegmentInnovation

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Noise a P ℱ} {X Y : Path Ω} {u u' : Density Ω} {A : Set Ω}
variable {τ : ℕ → Ω → ℝ} {n : ℕ} {w₀ : Ω}
open Joint Paper

omit m [IsProbabilityMeasure P] in
lemma clipped_across (h : IsCadlag (fun v => X (max v 0) w₀)) (hf : SPDE.Test f)
    (ht : t ∈ Ioc 0 T) :
    Across (fun r => output X f 0 (min r T) w₀) t
      (SPDE.eval (X t w₀) f - SPDE.eval (Paper.prior X w₀ t) f) := by
  let U := fun r => X (max r 0) w₀
  let D := fun r => SPDE.drift X f w₀ 0 (max r 0)
  let Z := fun r => SPDE.eval (U r) f - SPDE.eval (X 0 w₀) f - D r
  have hD : Continuous D := drift_continuous h hf
  have hl : Tendsto Z (𝓝[<] t)
      (𝓝 (SPDE.eval (Paper.prior X w₀ t) f - SPDE.eval (X 0 w₀) f - D t)) :=
    (((hf.eval_cont.tendsto _).comp (h.tendsto_nhdsLT_leftLim t)).sub_const _).sub
      ((hD.tendsto t).mono_left nhdsWithin_le_nhds)
  have hr : Tendsto Z (𝓝[≥] t) (𝓝 (Z t)) :=
    (((hf.eval_cont.tendsto _).comp (continuousWithinAt_Ioi_iff_Ici.mp (h.isRightContinuous t)).tendsto).sub_const _).sub
      ((hD.tendsto t).mono_left nhdsWithin_le_nhds)
  have hc : Tendsto (fun r => min r T) (𝓝 t) (𝓝 t) := by
    simpa only [id_eq,min_eq_left ht.2] using (continuous_id.min (continuous_const (y := T))).tendsto t
  have h₁ : Tendsto (fun r => min r T) (Joint.left t) (𝓝[<] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    exact eventually_mem_nhdsWithin.mono fun v hv => (min_le_left v T).trans_lt (show v < t from hv.2)
  have h₂ : Tendsto (fun r => min r T) (Joint.right t) (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds,?_⟩
    exact eventually_mem_nhdsWithin.mono fun v hv => le_min hv.2.le ht.2
  have he (A : Set ℝ) : (fun v => Z (min v T)) =ᶠ[𝓝[A] t]
      fun v => output X f 0 (min v T) w₀ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht.1)] with v hv
    simp only [Z,U,D,output,max_eq_left (le_min hv (ht.1.le.trans ht.2))]
  refine ⟨_,_,(hl.comp h₁).congr' (he _),(hr.comp h₂).congr' (he _),?_⟩
  simp only [Z,U,max_eq_left ht.1.le]
  ring

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.clipped_across

