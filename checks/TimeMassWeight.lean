import checks.WeakTerminal
import StableHeat.End.Initial

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson Joint
variable {a h x y τ T s t r C B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ η : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ} {Z : Ω → ℝ}
open SPDE.Dynkin
open Bands
abbrev slab (P : Measure Ω) (τ : ℝ) := (SPDE.clock P 0 τ).prod (volume : Measure ℝ)
def panel (u v : SPDE.Density Ω) (p : (Ω × ℝ) × ℝ) :=
  u p.1.2 p.1.1 p.2 + v p.1.2 p.1.1 p.2

lemma panel_meas (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v) :
    Measurable (panel u v) :=
  (hu.meas.add hv.meas).comp (((measurable_snd.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_fst)).prodMk measurable_snd)

omit [IsProbabilityMeasure P] in
lemma panel_nn (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (p : (Ω × ℝ) × ℝ) : 0 ≤ panel u v p :=
  add_nonneg (hx.nonneg _ _ _) (hy.nonneg _ _ _)

lemma totals_weight (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hφ : Measurable φ) (hn : ∀ r, 0 ≤ φ r) (hi : IntegrableOn φ (Ioc 0 τ)) :
    Budget (SPDE.clock P 0 τ) (fun p => φ p.2 * Dynkin.totals u v p)
      (2 * mass μ * ∫ r in Ioc 0 τ, φ r) := by
  have hm := (hφ.comp (measurable_snd (α := Ω))).mul
    (hx.predictable.total.add hy.predictable.total)
  have hb : Budget (volume.restrict (Ioc 0 τ)) φ (∫ r in Ioc 0 τ, φ r) :=
    ⟨ae_of_all _ hn,hi,le_rfl⟩
  have he := hb.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_nn μ))
  apply Budget.of_cap hm (ae_of_all _ fun p => mul_nonneg (hn p.2)
    (add_nonneg (integral_nonneg (hx.nonneg _ _)) (integral_nonneg (hy.nonneg _ _)))) he.pos
  rw [SPDE.clock,lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  refine (lintegral_mono_ae ?_).trans he.cap
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    Measure.ae_ae_of_ae_prod (time_slices hx le_rfl τ),
    Measure.ae_ae_of_ae_prod (time_slices hy le_rfl τ)] with r hr hu hv
  have hc := (Physical.mass_pair hx hy hr.1.le).scale (hn r)
  apply le_trans _ (hc.cap.trans_eq (congrArg ENNReal.ofReal (mul_comm _ _)))
  apply lintegral_mono_ae
  filter_upwards [hu,hv] with w h₁ h₂
  apply ENNReal.ofReal_le_ofReal
  exact (congrArg (φ r * ·) (congrArg₂ (·+·) h₁.total h₂.total)).le

end Details

end Manuscript

#print axioms Manuscript.Details.panel_meas
#print axioms Manuscript.Details.panel_nn
#print axioms Manuscript.Details.totals_weight

