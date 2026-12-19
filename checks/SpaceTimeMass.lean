import checks.TimeMassWeight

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
open Bands Jump

lemma panel_weight (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hφ : Measurable φ) (hn : ∀ r, 0 ≤ φ r) (hi : IntegrableOn φ (Ioc 0 τ)) :
    Budget (slab P τ) (fun p => φ p.1.2 * panel u v p)
      (2 * mass μ * ∫ r in Ioc 0 τ, φ r) := by
  apply Budget.prod ((hφ.comp (measurable_snd.comp measurable_fst)).mul
    (panel_meas hx.predictable hy.predictable))
    (ae_of_all _ fun p => mul_nonneg (hn _) (panel_nn hx hy p))
    (totals_weight hx hy hφ hn hi)
  filter_upwards [hx.slices le_rfl τ,hy.slices le_rfl τ] with p hu hv
  have hf : Budget volume (u p.2 p.1) (SPDE.total (u p.2 p.1)) :=
    ⟨ae_of_all _ hu.slice.nn,hu.slice.int,le_rfl⟩
  have hg : Budget volume (v p.2 p.1) (SPDE.total (v p.2 p.1)) :=
    ⟨ae_of_all _ hv.slice.nn,hv.slice.int,le_rfl⟩
  exact (hf.add hg).scale (hn p.2)

lemma panel_budget (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hτ : 0 ≤ τ) : Budget (slab P τ) (panel u v) (2*mass μ * τ) := by
  have h := panel_weight hx hy (measurable_const (a := (1:ℝ))) (fun _ => zero_le_one)
    (τ := τ) (integrableOn_const (by simp))
  simpa only [one_mul,setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioc_of_le hτ,
    sub_zero] using h

def ray (a τ h : ℝ) (u v : SPDE.Density Ω) (x : ℝ) (p : (Ω × ℝ) × ℝ) :=
  heatTest (Physical.lag τ h p.1.2) x p.2 ^ a * panel u v p

lemma ray_meas (hu : SPDE.Predictable ℱ u) (hv : SPDE.Predictable ℱ v) (a τ h : ℝ) :
    Measurable (uncurry (ray a τ h u v)) := by
  unfold uncurry ray
  refine Measurable.mul ?_ ((panel_meas hu hv).comp measurable_snd)
  unfold heatTest Physical.lag Heat.K
  fun_prop

omit [IsProbabilityMeasure P] in
lemma ray_nn (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (hh : 0 < h) (τ x : ℝ) (p : (Ω × ℝ) × ℝ) : 0 ≤ ray a τ h u v x p :=
  mul_nonneg (rpow_nonneg (heat_pos (Physical.lag_pos hh _ _) _ _).le _) (panel_nn hx hy p)

end Details

end Manuscript

#print axioms Manuscript.Details.panel_weight
#print axioms Manuscript.Details.panel_budget
#print axioms Manuscript.Details.ray_meas
#print axioms Manuscript.Details.ray_nn

