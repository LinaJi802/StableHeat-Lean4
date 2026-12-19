import checks.ThinZone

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

lemma thin_domination (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v) (hC : 0 < C)
    (hg : uniformDensity P X Y u v a C E τ T) (hh : 0 < h) (ht : h^γ a ≤ ξ) (hB : 0 < B) :
    thin u v h ξ B ≤ᵐ[zone θ P τ T] fun p => √6/B * thick u v h ξ p := by
  have hm : MeasurableSet {p | thin u v h ξ B p ≤ √6/B * thick u v h ξ p} :=
    measurableSet_le (mthin hx.predictable hy.predictable _ _ measurable_id' measurable_const)
      (measurable_const.mul (mthick hx.predictable hy.predictable _ measurable_id' measurable_const))
  refine (Measure.ae_prod_iff_ae_ae hm).mpr (ae_of_all _ (fun x => ?_))
  have hl := hm.preimage (show Measurable (fun z : ℝ × Ω => (x,z)) by fun_prop)
  refine (Measure.ae_prod_iff_ae_ae hl).mpr ?_
  filter_upwards [hg] with s hs
  obtain ⟨h',hu,hv⟩ := hs
  filter_upwards [hu,hv,(thick_at hx hy hC hh ht x h' hu hv).2] with ω huu hvv hi
  exact thin_le_thick hh hB huu hvv hi

def thinAverage (θ : Measure ℝ) (P : Measure Ω) (τ T : ℝ)
    (u v : SPDE.Density Ω) (h ξ B : ℝ) :=
  ∫ p, thin u v h ξ B p ∂zone θ P τ T

theorem thin_average (θ : Measure ℝ) [IsFiniteMeasure θ]
    (hx : SPDE.Solution N₀ μ X u) (hy : SPDE.Solution N₀ μ Y v) (hC : 0 < C)
    (hg : uniformDensity P X Y u v a C E τ T) (hh : 0 < h) (ht : h^γ a ≤ ξ) (hB : 0 < B) :
    let v' := √6/B * ∫ p, thick u v h ξ p ∂zone θ P τ T
    thinAverage θ P τ T u v h ξ B ≤ v' ∧
      v' ≤ (√6*area θ τ T*C)*ξ^(1+Qr a)/B := by
  have hf := thick_zone θ hx hy hC hg hh ht
  have hs := hf.scale (by positivity : 0 ≤ √6/B)
  have hl := thin_domination θ hx hy hC hg hh ht hB
  constructor
  · rw [thinAverage,← integral_const_mul]
    exact integral_mono_of_nonneg
      (ae_of_all _ (fun _ => integral_nonneg (fun _ => (thin_bounds _ _ hh _ _ _ _).1))) hs.int hl
  rw [← integral_const_mul]
  exact hs.le.trans_eq (by ring)

end Details

end Manuscript

#print axioms Manuscript.Details.thin_domination
#print axioms Manuscript.Details.thinAverage
#print axioms Manuscript.Details.thin_average
