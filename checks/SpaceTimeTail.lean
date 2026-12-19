import checks.PeakNorm

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a d T s t x y h ε C c : ℝ} {μ : SPDE.State} {u : SPDE.Density Ω} {R : Rain a P ℱ}
  {L D : Set (ℝ × ℝ)} {e z q : ℝ × ℝ} {f g : ℝ × ℝ → ℝ}
  {U : Ω → ℝ × ℝ → ℝ}
variable {i j : ℤ × ℤ} {k b : ℤ} {l n : ℕ} {S : Finset (ℤ × ℤ)}
  {r : ℝ × ℝ} {v : ℝ}
variable {X Y : Joint.Lone T}
variable [IsProbabilityMeasure P]

def costFactor (a T : ℝ) (μ : SPDE.State) := 8^a * T * mass μ * (T+1)^a

lemma costFactor_nn (a) (hT : 0 ≤ T) (μ : SPDE.State) :
    0 ≤ costFactor a T μ := by
  have := mass_nn μ
  unfold costFactor
  positivity

theorem sample_tail (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (μ : SPDE.State) (hT : 0 ≤ T) (hv : 2 * mass μ * (T+1) < v) :
    P.real (sizeFailure (sampleField R μ T d) v) ≤ costFactor a T μ * v^(-a) := by
  have ht : 0 < T+1 := by positivity
  have hp := (lt_div_iff₀ ht).mpr hv
  have hr : 0 < v := lt_of_le_of_lt (by have := mass_nn μ; positivity) hv
  have he : sizeFailure (sampleField R μ T d) v ≤ᵐ[P]
      {w | v / (T+1) < maxMass (R.path d μ) T w} := by
    filter_upwards [sample_le_peak R ha hd μ hT] with w hw h
    exact (div_lt_iff₀ ht).mpr (by rw [mul_comm]; exact lt_of_lt_of_le h hw)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)).trans
    ((Manuscript.Details.tail_by_fatou R ha hd μ hT hp).trans (le_of_eq ?_))
  rw [div_rpow hr.le ht.le,Real.rpow_neg ht.le,div_inv_eq_mul,costFactor]
  ring

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.costFactor_nn
#print axioms Manuscript.Mesh.sample_tail

