import checks.IntegratedField
import StableHeat.Area.Separation

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

namespace Coupled
set_option synthInstance.maxSize 512
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d e ξ : ℝ} {R : Rain a P ℱ} {δ η : ℕ → ℝ} {μ : SPDE.State}
  {i j n : ℕ} {κ : ℕ → ℕ}

def separated (ξ : ℝ) := {z | ξ ≤ shift z}

lemma separated_closed (ξ) : IsClosed (separated ξ) :=
  isClosed_le continuous_const shift_cont

variable [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure Space} {ρs : ℕ → ProbabilityMeasure Space}

lemma separated_before (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (hd : 0 < d) (he : 0 < e) (μ : SPDE.State) (ξ) :
    (Cloud.base a).real (Area.apart a μ d e ξ) ≤ (law R μ d e : Measure Space).real (separated ξ) := by
  rw [← Area.prob_eq R,law_measure,map_measureReal_apply (draw_meas ..)
    (separated_closed _).measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [shift_before R ha hd he μ] with w hw hh
  exact (le_of_lt hh).trans_eq hw.symm

theorem CoupledLaw.closed_gap (h : CoupledLaw R μ δ η ρ)
    (hg : ∀ n, ξ < (Cloud.base a).real (Area.apart a μ (δ n) (η n) ξ)) :
    ξ ≤ (ρ : Measure Space).real (separated ξ) := by
  have hw := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.joint_limit
    (separated_closed ξ)
  have hn (k) : ENNReal.ofReal ξ ≤ (laws R μ δ η k : Measure Space) (separated ξ) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal ((hg k).le.trans
      (separated_before R h.range_a (h.left_pos k) (h.right_pos k) μ ξ))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    ((le_limsup_of_frequently_le' (.of_forall hn)).trans hw)

end Coupled

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.Coupled.separated_closed
#print axioms Manuscript.Mesh.Coupled.separated_before
#print axioms Manuscript.Mesh.Coupled.CoupledLaw.closed_gap

