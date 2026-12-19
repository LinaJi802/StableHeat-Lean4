import checks.ThinComparison
import checks.DensityBands

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Jump Bands
variable {a h x y τ T s ξ B C E : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {θ : Measure ℝ} [IsFiniteMeasure θ] (q : Jump.Tune)

def uniformDensity (P : Measure Ω) (X Y : SPDE.Path Ω) (u v : SPDE.Density Ω)
    (a C E τ T : ℝ) :=
  ∀ᵐ s ∂volume.restrict (Ioc τ T), (∀ᵐ y, GoodAt P X Y u v a C E s y) ∧
    (∀ᵐ ω ∂P, Represents (X s ω) (u s ω)) ∧ (∀ᵐ ω ∂P, Represents (Y s ω) (v s ω))

lemma uniform_density (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v)
    (ha : a ∈ Ioo (1:ℝ) 2) (hτ : 0 < τ) (T) :
    ∃ C > 0, ∃ E > 0, uniformDensity P X Y u v a C E τ T := by
  obtain ⟨C,hC,E,hE,hg⟩ := good_times_direct hx hy ha hτ T
  exact ⟨C,hC,E,hE,hg.and ((Measure.ae_ae_of_ae_prod (time_slices hx hτ.le T)).and
    (Measure.ae_ae_of_ae_prod (time_slices hy hτ.le T)))⟩

lemma thin_zone (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v) (hE : 0 < E)
    (hg : uniformDensity P X Y u v a C E τ T)
    (hξ : 0 < ξ) (hh : 0 < h) (B) :
    Budget (zone θ P τ T) (thin u v h ξ B) (area θ τ T * (E*ξ^Qr a)) := by
  refine on_zone θ (mthin hx.predictable hy.predictable h B measurable_id' measurable_const)
    (fun _ => integral_nonneg (fun _ => (thin_bounds _ _ hh _ _ _ _).1)) (by positivity) ?_
  exact fun x => hg.mono fun _ hu => thin_at hx hy hE hξ hh x B hu.1

lemma thick_zone (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v) (hC : 0 < C)
    (hg : uniformDensity P X Y u v a C E τ T) (hh : 0 < h) (ht : h^γ a ≤ ξ) :
    Budget (zone θ P τ T) (thick u v h ξ) (area θ τ T * (C*ξ^(1+Qr a))) := by
  have hξ := (rpow_pos_of_pos hh _).trans_le ht
  refine on_zone θ (mthick hx.predictable hy.predictable h measurable_id' measurable_const)
    (fun _ => integral_nonneg (fun _ => thick_nn hx hy hh _ _ _)) (by positivity) ?_
  exact fun x => hg.mono fun _ hu => (thick_at hx hy hC hh ht x hu.1 hu.2.1 hu.2.2).1

end Details

end Manuscript

#print axioms Manuscript.Details.uniform_density
#print axioms Manuscript.Details.thin_zone
#print axioms Manuscript.Details.thick_zone
