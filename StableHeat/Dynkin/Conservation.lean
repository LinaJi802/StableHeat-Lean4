import StableHeat.Dynkin.Cells

/-! Preservation of mean mass on a cell and on a whole mesh. -/
noncomputable section
namespace StableHeat.SPDE
open Set Real Filter Topology MeasureTheory Poisson Heat Grid
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {a s t : ℝ} {N : Noise a P ℱ}
  {X Y : Path Ω} {μ η : State} {u v : Density Ω}

theorem Segment.mass_mean (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t) :
    (∫ ω, mass (X t ω) ∂P) = mass μ := by
  have he := h.mean_set ha (g := fun _ => 1) ⟨BB.const _,fun _ => zero_le_one⟩
    le_rfl ht MeasurableSet.univ
  have hc : Heat.P (t-0) (fun _ => 1) = fun _ => 1 := funext fun _ => P_const _ _ _
  simp only [hc,setIntegral_univ,eval_one] at he
  rw [he,integral_congr_ae (h.initial.mono (fun _ hw => congrArg mass hw)),
    integral_const,probReal_univ,one_smul]

theorem Solution.mass_mean (h : Solution N μ X u) (ha : a ∈ Ioo (1:ℝ) 2) (ht : 0 ≤ t) :
    (∫ ω, mass (X t ω) ∂P) = mass μ :=
  (h.segment t).mass_mean ha ht

namespace Dynkin

lemma total_mean (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ w, total (u w.2 w.1) ∂clock P s t) = (t-s)*mass μ := by
  have hi := h.total_integrable hs
  have hh := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (show ∀ᵐ w ∂P.prod (volume.restrict (Ioc s t)), Represents (X w.2 w.1) (u w.2 w.1)
      from h.slices hs))
  unfold clock
  rw [integral_prod_symm _ hi]
  have hc : (∫ _ in Ioc s t, mass μ) = (t-s)*mass μ := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst]
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioc] with r hr he
  rw [← (h.shrink he.2).mass_mean ha (hs.trans he.1.le)]
  exact integral_congr_ae (hr.mono fun _ hw => hw.total)

def sampledMass (X : Path Ω) : Cell Ω := fun _ b w => mass (X b w.1)

lemma sample_mass (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hst : s ≤ t) (n) :
    Increment P s t (inspect (sampledMass X) n s t) (t * mass μ - s * mass μ) := by
  refine telescope (G := fun r => r*mass μ) (fun r hr z hz ht => ?_) hs hst le_rfl n
  have h₁ := hr.trans hz
  refine ⟨((h.shrink ht).mass_bound h₁).1.comp_fst _,?_⟩
  unfold clock sampledMass
  rw [integral_fun_fst (fun ω => mass (X z ω)),(h.shrink ht).mass_mean ha h₁,smul_eq_mul,measureReal_def,
    Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hz),sub_mul]

lemma right_state {q : ℝ → State} (h : Cad q) {r} (hr : r ∈ Ioc s t) (hs : 0 ≤ s) :
    Tendsto (fun n => q (cell n s t r).2) atTop (𝓝 (q r)) := by
  have ht := isRightContinuous_iff_continuousWithinAt_Ici.mp
    (IsCadlag.isRightContinuous h) r
  have hp := hs.trans hr.1.le
  have hl := ht.tendsto.comp (converges hr).2
  simpa only [Function.comp_def,max_eq_left hp,
    max_eq_left (hp.trans (bounds _ hr).2.2.1)] using hl

omit [IsProbabilityMeasure P] in
lemma sample_converges (h : Segment N μ X u t) (hs : 0 ≤ s) :
    ∀ᵐ w ∂clock P s t, Tendsto (fun n => inspect (sampledMass X) n s t w) atTop
      (𝓝 (total (u w.2 w.1))) := by
  filter_upwards [clock_event h.cadlag s t,clock_time P s t,h.slices hs] with w hc hw hr
  rw [hr.total]
  exact (mass_cont.tendsto _).comp (right_state (q := fun r => X r w.1) hc hw hs)

lemma sample_same (h : Segment N μ X u t) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 ≤ s) (hst : s ≤ t) (n) :
    (∫ w, inspect (sampledMass X) n s t w ∂clock P s t) =
      ∫ w, total (u w.2 w.1) ∂clock P s t := by
  rw [(sample_mass h ha hs hst n).value,total_mean h ha hs hst,sub_mul]

end Dynkin
end StableHeat.SPDE
