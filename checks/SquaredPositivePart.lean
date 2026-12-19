import checks.ShiftedBarrier


noncomputable section
namespace StableHeat.Growth.Sampling
open Real Set MeasureTheory Filter Topology Heat SPDE Poisson SPDE.Dynkin
open scoped ENNReal NNReal
variable {a b c d l s t r T L ε δ h x y z C D R w v k : ℝ} {f g V W : ℝ → ℝ} {μ η : State}

universe υ
variable {B K ρ σ : ℝ}

def posSq (x : ℝ) := max x 0 ^ 2

theorem posSq_deriv (x : ℝ) : HasDerivAt posSq (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with y hy
    simp [posSq,max_eq_right (le_of_lt hy)]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun y : ℝ => max y 0) (𝓝[≠] 0) (𝓝 0) := by
      have hu : Continuous (fun y : ℝ => max y 0) := by fun_prop
      simpa only [max_self] using (hu.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : y ≠ 0 := hy
    rcases le_total y 0 with hu|hu
    · simp [slope_def_field,posSq,max_eq_right hu]
    simp only [slope_def_field,posSq,max_eq_left hu,max_self,sub_zero]
    field_simp
    ring
  rw [max_eq_left h.le]
  have hq : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by norm_num)
  apply hq.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with y hy
  rw [posSq,max_eq_left (le_of_lt hy)]

theorem posSq_smooth : ContDiff ℝ 1 posSq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (posSq_deriv x).differentiableAt,?_⟩
  rw [show deriv posSq = fun x => 2 * max x 0 from funext fun x => (posSq_deriv x).deriv]
  fun_prop

end StableHeat.Growth.Sampling

#print axioms StableHeat.Growth.Sampling.posSq_deriv
#print axioms StableHeat.Growth.Sampling.posSq_smooth

