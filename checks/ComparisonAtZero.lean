import checks.RelativeInitialError

noncomputable section
namespace StableHeat.Mix
open Real Set MeasureTheory Filter Topology Heat Function
open scoped ENNReal NNReal

variable {a L d l t s r T x y z C D δ : ℝ} {f g : ℝ → ℝ} {u v F G V : SpaceTime}
  {A b : ℝ → ℝ} {i j n : ℕ}

variable {c h ε η R m : ℝ} {Q W : SpaceTime} {S : Set ℝ}

theorem FromZero.compare_integrable (hu : FromZero Q V u) (hv : FromZero Q W v)
    (hb : Rate b) (hd : ∀ r > 0, ∀ x, W r x - V r x ≤ b r) (ht : 0 < t) (x) :
    u t x ≤ exp (∫ r in 0..t, b r) * v t x := by
  obtain ⟨c,hc⟩ := hu.bound
  obtain ⟨d,hh⟩ := hv.bound
  have he : Tendsto (fun s => (1 - ∫ r in 0..s, k d r) * u t x) (𝓝[>] 0) (𝓝 (u t x)) := by
    simpa using! ((zero_budget (k_rate hh.pos)).const_sub 1).mul_const (u t x)
  apply le_of_tendsto he
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  have hi := (hb.int t ht).mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hs.1.le hs.2))
  have hj : (∫ r in s..t, b r) ≤ ∫ r in 0..t, b r := by
    apply intervalIntegral.integral_mono_interval hs.1.le hs.2 le_rfl _ (hb.int _ ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hb.nn _ hy.1
  have hk := (hu.closed_interval hs.1 hs.2).scale hs.1 (1 - ∫ r in 0..s, k d r)
  exact (hk.integrated_comparison (hv.closed_interval hs.1 hs.2) hs.2 (hc.rate_on hs.1 _)
    (fun _ hr => hv.inside.nn _ (hs.1.trans_le hr.1))
    (hh.scale_start hv.inside hv.solution hu.inside hs.1) hi
    (fun r hr => hd _ (hs.1.trans_le hr.1)) x).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hj) (hv.inside.nn t ht x))

theorem FromZero.order (hu : FromZero Q V u) (hv : FromZero Q W v)
    (hd : ∀ r > 0, ∀ x, W r x ≤ V r x) (ht : 0 < t) (x) : u t x ≤ v t x := by
  have hb : Rate (fun _ => (0:ℝ)) :=
    ⟨measurable_const,fun _ _ => le_rfl,fun _ _ => intervalIntegrable_const⟩
  simpa using hu.compare_integrable hv hb (fun _ hr y => sub_nonpos.mpr (hd _ hr y)) ht x

theorem FromZero.unique (hu : FromZero Q V u) (hv : FromZero Q V v)
    (ht : 0 < t) (x) : u t x = v t x :=
  le_antisymm (hu.order hv (fun _ _ _ => le_rfl) ht x) (hv.order hu (fun _ _ _ => le_rfl) ht x)

end StableHeat.Mix

#print axioms StableHeat.Mix.FromZero.compare_integrable
#print axioms StableHeat.Mix.FromZero.order
#print axioms StableHeat.Mix.FromZero.unique

