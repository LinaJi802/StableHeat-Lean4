import checks.WindowPeakExcess

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open StableHeat.SPDE StableHeat.Poisson StableHeat.Counting StableHeat.Joint
open StableHeat.SPDE.Dynkin StableHeat.Levy
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t v r h δ ε k c b x y z L : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω}
  {R : Rain a P ℱ} {N : Noise a P ℱ} {F : Poisson.Field Ω} {E B : Set Ω} {w : Ω}
  {τ : Ω → ℝ} {X Y U V : Ω → ℝ} {I J K M : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
variable [IsProbabilityMeasure P]

lemma small_scale (H : ShortWindow a μ T) (hd : 0 < d)
    (he : 57600 * d^a ≤ errorConstant a * T * mass μ) :
    240 * d ≤ sigma a d T μ := by
  have hh := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hd.le (2-a))
  rw [mul_assoc 57600,← Real.rpow_add hd,add_sub_cancel,Real.rpow_two] at hh
  have hs := sigma_sq H hd
  rw [exact_error_constant] at hs
  have hz := sigma_pos H hd
  nlinarith only [hh,hs,hz,hd]

lemma eventually_small_scale (H : ShortWindow a μ T) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 240 * d ≤ sigma a d T μ := by
  have hp : 0 < errorConstant a := by
    have hc := Cut.err_pos H.range zero_lt_one
    rwa [exact_error_constant,Real.one_rpow,mul_one] at hc
  have hb := mul_pos (mul_pos hp H.time.1) (Mix.mass_pos H.initial)
  have hu := (tendsto_id (α := ℝ) (x := 𝓝 0) |>.rpow_const_nhds_zero
    (zero_lt_one.trans H.range.1)).const_mul 57600
  rw [mul_zero] at hu
  filter_upwards [self_mem_nhdsWithin, (hu.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hb)] with d hd he
  exact small_scale H hd (le_of_lt he)

lemma eventually_short_window (ha : a ∈ Ioo (1:ℝ) 2) (hμ : μ ≠ 0) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), ShortWindow a μ T := by
  have hc : Continuous (risk a μ) := by unfold risk; fun_prop
  have hh : Tendsto (risk a μ) (𝓝[>] 0) (𝓝 0) := by
    have h : risk a μ 0 = 0 := by simp [risk]
    have hi := hc.tendsto 0
    rw [h] at hi
    exact hi.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num),
    hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4096))] with T ht hu hv
  exact ⟨ha,hμ,⟨ht,hu.2.le⟩,le_of_lt hv⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.small_scale
#print axioms Manuscript.Mesh.eventually_small_scale
#print axioms Manuscript.Mesh.eventually_short_window

