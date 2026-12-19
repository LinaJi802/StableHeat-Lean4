import checks.AllHorizons

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
variable {Ω Δ E : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} {Q : Measure Δ} {ℱ : Filtration ℝ m} {ℋ : Filtration ℝ m'}
  {a c T ε : ℝ} {φ : ℝ → ℝ} {μ : SPDE.State} {δ : ℕ → ℝ}
  {N : Noise a P ℱ} {F : Ω → Lone T} {R : Rain a Q ℋ}
  {ρ : ProbabilityMeasure E} {ρs : ℕ → ProbabilityMeasure E}
  {V : E → Lone T} {Y : E → Measure StableHeat.Mark}
  {l : ℕ}
variable [IsProbabilityMeasure Q]
variable [IsProbabilityMeasure P]
variable {U : ℕ → SPDE.Density Ω} {A : ∀ n : ℕ, Ω → Lone n} {i j : ℕ} {B : ∀ n : ℕ, E → Lone n}


def shorten (i : ℕ) (X : Lone j) : Lone i := pack i X

lemma shorten_ae (hij : i ≤ j) (X : Lone j) :
    ⇑(shorten i X) =ᵐ[strip i] X :=
  pack_coe ((L1.integrable_coeFn X).mono_measure (strip_smaller (Nat.cast_le.mpr hij)))

lemma shorten_contraction (hij : i ≤ j) :
    LipschitzWith 1 (shorten (j := j) i) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  have hs := strip_smaller (Nat.cast_le.mpr hij)
  rw [shorten,shorten,pack_dist ((L1.integrable_coeFn X).mono_measure hs)
    ((L1.integrable_coeFn Y).mono_measure hs),NNReal.coe_one,one_mul,distance_formula]
  exact integral_mono_measure hs (ae_of_all _ fun _ => abs_nonneg _)
    ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs

lemma sample_shortens (R : Rain a Q ℋ) (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < ε)
    (μ : SPDE.State) (hij : i ≤ j) :
    ∀ᵐ w ∂Q, sampleField R μ i ε w = shorten i (sampleField R μ j ε w) := by
  filter_upwards [(reading_sample R ha hd μ i).represents,
    (reading_sample R ha hd μ j).represents] with w hi hj
  exact Lp.ext (hi.symm.trans ((hj.filter_mono (ae_mono (strip_smaller (Nat.cast_le.mpr hij)))).trans
    (shorten_ae hij _).symm))

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.shorten_contraction
#print axioms Manuscript.Mesh.sample_shortens

