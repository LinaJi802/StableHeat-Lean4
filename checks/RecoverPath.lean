import checks.RationalLimits

noncomputable section
namespace StableHeat.Restart.Skeleton
open Real Set MeasureTheory Filter Topology Heat
open scoped ENNReal NNReal

open Metric
variable {E : Type} [MetricSpace E] {F : ℚ → E} {X : ℝ → E} {t ε : ℝ}

open Classical in
def version [Inhabited E] (F : ℚ → E) (s : ℝ) :=
  if regular F then (right s).limUnder F else default

variable [Inhabited E] [CompleteSpace E]

lemma transfer (hf : regular F) {S : Set ℝ} (hs : IsOpen S) {x : E}
    (h : Tendsto F (comap (fun q : ℚ => (q:ℝ)) (𝓝[S] t)) (𝓝 x)) :
    Tendsto (version F) (𝓝[S] t) (𝓝 x) := by
  refine tendsto_def.mpr fun A hA => ?_
  obtain ⟨B,hB,hc,hb⟩ := exists_mem_nhds_isClosed_subset hA
  obtain ⟨W,hw,he⟩ := mem_comap.mp (h hB)
  obtain ⟨U,hu,ht,hw'⟩ := mem_nhdsWithin.mp hw
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds ht),self_mem_nhdsWithin]
    with r hr hr'
  change version F r ∈ A
  rw [version,ite_eq_left hf]
  refine hb (hc.mem_of_tendsto (right_limit hf r) ?_)
  have hv : W ∈ 𝓝[>] r := mem_nhdsWithin_of_mem_nhds
    (mem_of_superset ((hu.inter hs).mem_nhds (show r ∈ U ∩ S from ⟨hr,hr'⟩)) hw')
  exact mem_comap.mpr ⟨W,hv,he⟩

theorem cadlag (F : ℚ → E) : IsCadlag (version F) := by
  by_cases h : regular F
  · constructor
    · intro t
      change Tendsto _ (𝓝[>] t) (𝓝 (version F t))
      rw [version,ite_eq_left h]
      exact transfer h isOpen_Ioi (right_limit h t)
    exact fun t => ⟨_,transfer h isOpen_Iio (left_limit h t)⟩
  have he : version F = fun _ => default := funext fun _ => ite_eq_right h
  rw [he]
  exact ⟨continuous_const.isRightContinuous,fun _ => ⟨_,tendsto_const_nhds⟩⟩

omit [CompleteSpace E] in
theorem recovers (hc : IsCadlag X) : version (fun q => X q) = X := by
  funext t
  rw [version,ite_eq_left (regular_of_cadlag hc)]
  exact ((show Tendsto X (𝓝[>] t) (𝓝 (X t)) from hc.isRightContinuous t).comp
    (show Tendsto (fun q : ℚ => (q:ℝ)) (right t) (𝓝[>] t) from tendsto_comap)).limUnder_eq

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

open Classical in
theorem measurable_version (t : ℝ) :
    Measurable (fun F : ℚ → E => version F t) := by
  let c (q : ℚ) (F : ℚ → E) := if regular F then F q else default
  refine measurable_of_tendsto_metrizable' (f := c) (right t)
    (fun q => Measurable.ite regular_meas (measurable_pi_apply q) measurable_const)
    (tendsto_pi_nhds.mpr fun F => ?_)
  by_cases h : regular F
  · simpa only [c,version,ite_eq_left h] using right_limit h t
  simp only [c,version,ite_eq_right h]
  exact tendsto_const_nhds

end StableHeat.Restart.Skeleton

#print axioms StableHeat.Restart.Skeleton.cadlag
#print axioms StableHeat.Restart.Skeleton.recovers
#print axioms StableHeat.Restart.Skeleton.measurable_version

