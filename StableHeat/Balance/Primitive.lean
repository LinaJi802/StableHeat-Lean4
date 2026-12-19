import StableHeat.Balance.Rectangle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Recover a primitive from the balance on positive subintervals.
The source is integrable all the way down to zero. -/
noncomputable section
namespace StableHeat.Balance
open Real Set Filter Topology MeasureTheory
variable {D G J : ℝ → ℝ}

structure Increment (D G J : ℝ → ℝ) : Prop where
  pos : ∀ h ∈ Ioc (0:ℝ) 1, 0 ≤ D h
  limit : Tendsto D (𝓝[>] 0) (𝓝 0)
  input : IntegrableOn G (Ioc 0 1)
  nn : ∀ h > 0, 0 ≤ J h
  localInt : ∀ x ∈ Ioc (0:ℝ) 1, IntegrableOn J (Ioc x 1)
  eqn : ∀ x y, 0 < x → x ≤ y → y ≤ 1 → D y + (∫ h in Ioc x y, G h) =
    D x + ∫ h in Ioc x y, J h

namespace Increment
variable (b : Increment D G J)
include b

lemma full : IntegrableOn J (Ioc 0 1) := by
  have hi : IntegrableOn (fun h => ‖G h‖) (Ioc 0 1) := b.input.norm
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (I := D 1+∫ h in Ioc 0 1, ‖G h‖)
    (fun n => b.localInt _ (Physical.mesh_small n))
      (tendsto_nhdsWithin_iff.mp SPDE.mesh_limit).1 (Eventually.of_forall fun n => ?_)
  have hx := Physical.mesh_small n
  have hm : Ioc (SPDE.mesh n) 1 ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_left hx.1.le
  have he := b.eqn _ _ hx.1 hx.2 le_rfl
  have hu : (∫ h in Ioc (SPDE.mesh n) 1, G h) ≤ ∫ h in Ioc 0 1, ‖G h‖ :=
    (integral_mono (b.input.mono_set hm) (hi.mono_set hm) (fun r => by simpa using le_abs_self (G r))).trans (setIntegral_mono_set hi
      (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall hm))
  have hk : (∫ h in Ioc (SPDE.mesh n) 1, ‖J h‖) = ∫ h in Ioc (SPDE.mesh n) 1, J h := by
    apply setIntegral_congr_fun measurableSet_Ioc
    exact fun h hh => Real.norm_of_nonneg (b.nn h (hx.1.trans hh.1))
  rw [hk]
  linarith only [he,hu,b.pos _ hx]

lemma primitive {y : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) :
    D y + (∫ h in Ioc 0 y, G h) = ∫ h in Ioc 0 y, J h := by
  have hm : Ioc 0 y ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc_right hy.2
  have hi := b.input.mono_set hm
  have hj := b.full.mono_set hm
  have hv := b.limit.add (Jump.primitive_zero b.input)
  have hw := hv.sub (Jump.primitive_zero b.full)
  simp only [add_zero,sub_zero] at hw
  have hk := hw.const_add (∫ h in Ioc 0 y, J h)
  rw [add_zero] at hk
  refine tendsto_nhds_unique tendsto_const_nhds (hk.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT hy.1] with x hx
  have ht : Ioc x y ⊆ Ioc 0 y := Ioc_subset_Ioc_left hx.1.le
  have hs : Ioc 0 x ⊆ Ioc 0 y := Ioc_subset_Ioc_right hx.2
  linarith only [b.eqn x y hx.1 hx.2 hy.2,
    join hx.1.le hx.2 (hi.mono_set hs) (hi.mono_set ht),
    join hx.1.le hx.2 (hj.mono_set hs) (hj.mono_set ht)]

theorem derivative :
    ∀ᵐ h ∂volume.restrict (Ioc (0:ℝ) 1), HasDerivAt D (J h-G h) h := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr b.input
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr b.full
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hi.ae_hasDerivAt_integral,
    ae_restrict_of_ae hj.ae_hasDerivAt_integral] with h hh hu hv
  have hs := mem_uIcc_of_le hh.1.le hh.2.le
  have h₀ := left_mem_uIcc (a := (0:ℝ)) (b := (1:ℝ))
  refine ((hv hs 0 h₀).sub (hu hs 0 h₀)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with r hr
  simp only [Pi.sub_apply,intervalIntegral.integral_of_le hr.1.le]
  exact eq_sub_of_add_eq (b.primitive ⟨hr.1,hr.2.le⟩)

end Increment
end StableHeat.Balance
