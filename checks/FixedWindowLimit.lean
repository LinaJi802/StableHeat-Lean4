import checks.ActualMean

noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

/-! First let ℓ tend to infinity with b fixed. The limit is taken on
the numerical bound, independently of any family of solutions. -/

lemma time_fraction (L : ℝ) :
    Tendsto (fun l : ℝ => (days l L).real univ / l) atTop (𝓝 (1/2)) := by
  have hh : Tendsto (fun l : ℝ => (1/2:ℝ) - (1+L)/l) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero,id_eq] using
      (tendsto_const_nhds (x := (1/2:ℝ))).sub ((tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).const_div_atTop (1+L))
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (2*(1+L)),eventually_gt_atTop (0:ℝ)] with l hl h
  rw [days_size,max_eq_left (by linarith)]
  field_simp
  ring

def limitFloor (a C b L D R m : ℝ) :=
  (1/2 - m/R) * entryValue a C b L D R -
    20*(∫ t in Ioc 0 L, survival a C b t)/price a b

theorem fixed_limit (a C b L D R m : ℝ) {e : ℝ → ℝ}
    (he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun h => meanFloor a C b L D R (ell h) (e h) m) (𝓝[>] (0:ℝ))
      (𝓝 (limitFloor a C b L D R m)) := by
  let x := 20*(∫ t in Ioc 0 L, survival a C b t)/price a b
  have hx := (((((time_fraction L).comp ell_top).sub_const (m/R)).mul_const
    (entryValue a C b L D R)).sub (he.const_mul 2)).sub_const x
  simp only [mul_zero,sub_zero,Function.comp_def] at hx
  refine hx.congr' ?_
  filter_upwards [ell_top.eventually (eventually_gt_atTop (0:ℝ))] with h hh
  exact (mean_floor_eq hh a C b L D R (e h) m).symm

def cutoffSize (m : ℝ) := 4*|m|+1

lemma cutoff_pos (m : ℝ) : 0 < cutoffSize m := by unfold cutoffSize; positivity

lemma cutoff_gain (m : ℝ) : 1/4 ≤ 1/2 - m/cutoffSize m := by
  have hh : m/cutoffSize m ≤ 1/4 := by
    rw [div_le_iff₀ (cutoff_pos _)]
    unfold cutoffSize
    linarith [le_abs_self m]
  linarith

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.time_fraction
#print axioms StableHeat.Growth.Sampling.fixed_limit
#print axioms StableHeat.Growth.Sampling.cutoff_gain

