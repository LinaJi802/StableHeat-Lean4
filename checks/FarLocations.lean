import checks.LevyInterval

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Details
open StableHeat

open SPDE Heat Bands
variable {a b c d e h s t τ T r x y z C Q L : ℝ}
  {f g : ℝ → ℝ} {μ η : State}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {N : Poisson.Noise a P ℱ} {X Y : SPDE.Path Ω} {u v : SPDE.Density Ω}
  {U V R : Ω → ℝ} {w : Ω}
open Both Geometric
variable {k B H₀ ε ξ δ : ℝ}
open SPDE.Dynkin

def farLocations (ε : ℝ) (f g : ℝ → ℝ) := {z | ε*(f z+g z) < |f z-g z|}

lemma strict_locations (ha : 1 < a) (hf : Slice f) (hg : Slice g) (ε) :
    (∫ z in farLocations ε f g, K 1 z^a*(f z+g z)) ≤ ∫ z, far a ε f g z := by
  have hm : MeasurableSet (farLocations ε f g) :=
    measurableSet_lt (measurable_const.mul (hf.meas.add hg.meas))
      (continuous_abs.measurable.comp (hf.meas.sub hg.meas))
  rw [← integral_indicator hm]
  refine integral_mono ((density_budget ha hf hg).int.indicator hm)
    (far_budget ha hf hg ε).int ?_
  intro y
  by_cases hy : y ∈ farLocations ε f g
  · rw [indicator_of_mem hy,far,ite_eq_left (le_of_lt hy)]
  rw [indicator_of_notMem hy]
  exact far_nn _ _ hf hg _

lemma positive_pairings (E : Ground a) (hf : Slice f) (hg : Slice g)
    (hb : 0 < b) (hm : b ≤ minor f g) (hu : bothF a f g ≤ b⁻¹) :
    0 < pair f (G E) ∧ 0 < pair g (G E) ∧
    exp (-(b⁻¹)/2)*(lowerG E*b) ≤ prefactor E f g := by
  have h₁ := (mul_le_mul_of_nonneg_left (hm.trans (min_le_left _ _))
    (lowerG_pos E).le).trans (pair_G E hf)
  have h₂ := (mul_le_mul_of_nonneg_left (hm.trans (min_le_right _ _))
    (lowerG_pos E).le).trans (pair_G E hg)
  have hp := mul_pos (lowerG_pos E) hb
  refine ⟨hp.trans_le h₁,hp.trans_le h₂,?_⟩
  unfold bothF at hu
  refine mul_le_mul (exp_le_exp.mpr (by linarith)) ?_ hp.le (exp_pos _).le
  rw [← sqrt_mul_self hp.le]
  exact sqrt_le_sqrt (mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁))

end Details

end Manuscript

#print axioms Manuscript.Details.strict_locations
#print axioms Manuscript.Details.positive_pairings

