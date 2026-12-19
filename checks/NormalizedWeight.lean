import checks.ExponentialAverage
import checks.EndpointComparison

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open StableHeat.SPDE Jump Physical
variable {a h x y τ T s ξ B C H L b k ε t r z : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  (q : Jump.Tune)
open Bands Jump.Tune

variable {w G e : ℝ → ℝ} {c D : ℝ}

lemma weight_lower (hH : 0 < H) (hw : IntegrableOn w (Ioc 0 H))
    (hwc : ∀ r ∈ Ioc 0 H, c ≤ w r) :
    c*H ≤ ∫ r in Ioc 0 H, w r := by
  have hi : IntegrableOn (fun _ => c) (Ioc 0 H) := integrableOn_const (by simp)
  have ht := integral_mono_ae hi hw ((ae_restrict_mem measurableSet_Ioc).mono hwc)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hH.le,sub_zero,mul_comm] at ht
  exact ht

theorem normalize (hH : 0 < H) (hc : 0 < c)
    (hw : IntegrableOn w (Ioc 0 H)) (hwr : ∀ r ∈ Ioc 0 H, w r ∈ Icc c 1)
    (hg : IntegrableOn (fun r => w r * G r) (Ioc 0 H))
    (he : 0 ≤ᵐ[volume.restrict (Ioc 0 H)] e) (hi : IntegrableOn e (Ioc 0 H))
    (hD : ∀ r ∈ Ioc 0 H, D ≤ G r)
    (hA : (∫ r in Ioc 0 H, w r * G r) ≤ ∫ r in Ioc 0 H, w r * e r) :
    D ≤ (∫ r in Ioc 0 H, w r * e r) / (∫ r in Ioc 0 H, w r) ∧
    (∫ r in Ioc 0 H, w r * e r) / (∫ r in Ioc 0 H, w r) ≤
      ((∫ r in Ioc 0 H, e r)/H)/c := by
  have hl := weight_lower hH hw (c := c) (fun r hr => (hwr r hr).1)
  have hp := (mul_pos hc hH).trans_le hl
  have ht := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := H))
  constructor
  · apply (le_div_iff₀ hp).mpr
    rw [← integral_const_mul]
    refine (integral_mono_ae (hw.const_mul D) hg ?_).trans hA
    filter_upwards [ht] with r hr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hD r hr) (hc.le.trans (hwr r hr).1)
  · have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 H)] (fun r => w r*e r) :=
      (ht.and he).mono fun r hr => mul_nonneg (hc.le.trans (hwr r hr.1).1) hr.2
    rw [show ((∫ r in Ioc 0 H, e r)/H)/c = (∫ r in Ioc 0 H, e r)/(c*H) by ring]
    exact (div_le_div_of_nonneg_right (integral_mono_of_nonneg hn hi
      ((ht.and he).mono fun r hr => mul_le_of_le_one_left hr.2 (hwr r hr.1).2)) hp.le).trans
        (div_le_div_of_nonneg_left (integral_nonneg_of_ae he) (mul_pos hc hH) hl)

end Details

end Manuscript

#print axioms Manuscript.Details.weight_lower
#print axioms Manuscript.Details.normalize

