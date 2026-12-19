import checks.StaticInput

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open Heat SPDE Poisson
variable {a b c s t r h τ d B C D J η ε δ x y : ℝ} {f g : ℝ → ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : SPDE.State} {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ}
  {X : SPDE.Path Ω} {u : SPDE.Density Ω}
open SPDE.Dynkin Jump
variable {Y : SPDE.Path Ω} {v : SPDE.Density Ω} {T ε : ℝ}

lemma cost_split {S : Type*} [MeasurableSpace S] {F H : S → ℝ} {ν : Measure S}
    (hf : Measurable F) (hh : Measurable H) (hi : Integrable (fun p => toll (H p)) ν)
    (hb : ∀ᵐ p ∂ν, |F p| ≤ |H p|) :
    IntegrableOn (fun p => |F p|) {p | 1 < |H p|} ν ∧
    IntegrableOn (fun p => (F p)^2) {p | |H p| ≤ 1} ν := by
  have hc := (smallLarge_int hh).mpr hi
  constructor
  · refine hc.integrableOn.mono' hf.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem (measurableSet_lt
      measurable_const hh.norm)] with p hp hu
    change 1 < |H p| at hu
    rw [Real.norm_eq_abs,abs_abs,smallLarge]
    exact le_min (hp.trans (by nlinarith only [hu,sq_abs (H p)])) hp
  · refine hc.integrableOn.mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hb,ae_restrict_mem (measurableSet_le
      hh.norm measurable_const)] with p hp hu
    change |H p| ≤ 1 at hu
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),smallLarge]
    have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs,sq_abs] at hs
    exact le_min hs (hs.trans (by nlinarith only [hu,sq_abs (H p),abs_nonneg (H p)]))

end Details

end Manuscript

#print axioms Manuscript.Details.cost_split

