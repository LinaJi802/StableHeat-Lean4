import checks.MeanBeforeExtension

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Poisson
variable {a T s t r B : ℝ} {Ω : Type*} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : SPDE.State} {ℱ : Filtration ℝ m}
  {N₀ : Poisson.Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {f g d : SPDE.Surface} {φ : ℝ → ℝ}
open Heat
variable {φ' ψ : ℝ → ℝ} {A : Set Ω}

def evolved (μ : SPDE.State) (t : ℝ) : Measure ℝ :=
  Measure.map (fun z : ℝ × ℝ => z.1 + √t * z.2) ((μ : Measure ℝ).prod Form.m)

instance evolvedFinite (μ : SPDE.State) (t : ℝ) : IsFiniteMeasure (evolved μ t) := by
  unfold evolved
  infer_instance

theorem bb_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (hφ : BB φ) :
    Integrable φ ν := by
  obtain ⟨C,hc⟩ := hφ.bound
  exact (integrable_const C).mono' hφ.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hc x)

theorem evolved_integral (μ : SPDE.State) (t : ℝ) (hφ : BB φ) :
    (∫ x, φ x ∂evolved μ t) = eval μ (Heat.P t φ) := by
  have hm : Measurable (fun z : ℝ × ℝ => z.1 + √t * z.2) := by fun_prop
  rw [evolved,integral_map hm.aemeasurable hφ.meas.aestronglyMeasurable]
  have hi := (integrable_map_measure hφ.meas.aestronglyMeasurable hm.aemeasurable).mp
    (bb_integrable (evolved μ t) hφ)
  exact integral_prod _ hi

end Details

end Manuscript

#print axioms Manuscript.Details.evolved_integral
#print axioms Manuscript.Details.bb_integrable

