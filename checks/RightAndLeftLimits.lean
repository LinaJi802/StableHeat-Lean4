import checks.AgainstContinuousPaths

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma continuous_from_pace (h : ∀ T, ∃ R, Paced T R D ∅) :
    Continuous (fun t => D (max t 0)) := by
  rw [continuous_iff_continuousAt]
  intro t
  let T := max t 0 + 1
  obtain ⟨R,hr⟩ := h T
  obtain ⟨C,_,hc⟩ := paced_distance hr
  have hu : Tendsto (fun s => max s 0) (𝓝 t) (𝓝 (max t 0)) :=
    (continuous_id.max continuous_const).continuousAt
  have ht : max t 0 < T := lt_add_one _
  have hl := (hu.dist (tendsto_const_nhds (x := max t 0))).const_mul C
  rw [dist_self,mul_zero] at hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [hu.eventually (gt_mem_nhds ht)] with r h'
  exact hc _ ⟨le_max_right ..,ht.le⟩ _ ⟨le_max_right ..,le_of_lt h'⟩

lemma noise_starts (a d u f w) : testedNoise a d u f 0 w = 0 := by
  simp [testedNoise,innovationAt,Joint.output,drift]

theorem noise_cadlag (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hi : Good a d u.1 w) (hj : Good a d u.2 w) (hf : Mask f L) :
    IsCadlag (fun t => testedNoise a d u f (max t 0) w) := by
  have hc := eval_continuous hf.reg.smooth.continuous hf.abs_le
  have h₁ := (hi.cadlag (zero_lt_one.trans ha.1) hd.le).continuous_comp hc
  have h₂ := (hj.cadlag (zero_lt_one.trans ha.1) hd.le).continuous_comp hc
  have hx : IsCadlag (fun t => track a d u f w (max t 0)) := h₁.sub h₂
  have h₃ := continuous_from_pace (drift_paced ha hd hi hj hf)
  have he : (fun t => testedNoise a d u f (max t 0) w) =
      fun t => track a d u f w (max t 0) - track a d u f w 0 -
        testedDrift a d u f (max t 0) w := by
    funext t
    linarith only [track_components a d u f w (max t 0)]
  rw [he]
  exact (hx.sub (IsCadlag.const (c := track a d u f w 0))).sub h₃.isCadlag

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.continuous_from_pace
#print axioms StableHeat.Cut.Concentration.noise_starts
#print axioms StableHeat.Cut.Concentration.noise_cadlag

