import checks.SpatialPair

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Joint
variable {φ ψ : ℝ → ℝ} {a c d T s t x y : ℝ} {μ : SPDE.State}
  {X Y : Lone T} {u v : Timeline T} {f g : ℝ → ℝ}

def accumulate (u : Timeline T) (t : ℝ) := ∫ r in Iic t, u r ∂spanTime T

lemma accumulate_meas (u : Timeline T) : Measurable (accumulate u) := by
  let g : ℝ × ℝ → ℝ :=
    {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z => u z.2)
  have hg : Measurable g :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_snd).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have he : accumulate u = fun t => ∫ r, g (t,r) ∂spanTime T := by
    funext t
    rw [accumulate,← integral_indicator measurableSet_Iic]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by
      classical
      simp only [g,indicator_apply,mem_ofPred_eq,mem_Iic]
  rw [he]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

lemma accumulate_eq (u : Timeline T) (ht : t ≤ T) :
    accumulate u t = ∫ r in Ioc (0:ℝ) t, u r := by
  change (∫ r, u r ∂(volume.restrict (Ioc (0:ℝ) T)).restrict (Iic t)) = _
  rw [Measure.restrict_restrict measurableSet_Iic]
  have he : Iic t ∩ Ioc (0:ℝ) T = Ioc (0:ℝ) t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans ht⟩⟩
  rw [he]

lemma accumulate_bound (u v : Timeline T) (t) :
    |accumulate u t - accumulate v t| ≤ dist u v := by
  rw [accumulate,accumulate,time_distance,Loeb.delta,
    ← integral_sub (L1.integrable_coeFn u).integrableOn (L1.integrable_coeFn v).integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v)).abs
      (ae_of_all _ fun _ => abs_nonneg _))

lemma accumulate_int (u : Timeline T) : Integrable (accumulate u) (spanTime T) := by
  refine (integrable_const ‖u‖).mono' (accumulate_meas u).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs,L1.norm_eq_integral_norm,accumulate]
  exact abs_integral_le_integral_abs.trans (le_trans
    (setIntegral_le_integral (L1.integrable_coeFn u).abs (ae_of_all _ fun _ => abs_nonneg _))
    (integral_congr_ae (ae_of_all _ fun _ => (Real.norm_eq_abs _).symm)).le)

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.accumulate_meas
#print axioms Manuscript.Mesh.accumulate_eq
#print axioms Manuscript.Mesh.accumulate_bound
#print axioms Manuscript.Mesh.accumulate_int

