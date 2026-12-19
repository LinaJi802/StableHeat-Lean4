import checks.LimitExtraction
import checks.CutLawProof

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details

open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
variable {p : StableHeat.Mark} {i j n : ℕ} {K : Set StableHeat.Mark} {ν : Measure StableHeat.Mark}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t T ε d : ℝ} {R : Rain a P ℱ} {δ : ℕ → ℝ} {μ : SPDE.State}
  [IsProbabilityMeasure P]
variable {ρ : ProbabilityMeasure SampleSpace} {κ : ℕ → ℕ}
variable {Z : Noise a P ℱ} {X : SPDE.Path Ω} {u : SPDE.Density Ω}
  {F : Ω → Lone T} {G : Ω → Lone s}

def truncateAt (s : ℝ) (Y : Lone T) : Lone s := pack s Y

lemma truncateAt_cont (hs : s ≤ T) : Continuous (truncateAt (T := T) s) := by
  suffices LipschitzWith 1 (truncateAt (T := T) s) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  have ht := strip_smaller hs
  rw [truncateAt,truncateAt,pack_dist ((L1.integrable_coeFn X).mono_measure ht)
    ((L1.integrable_coeFn Y).mono_measure ht),NNReal.coe_one,one_mul,distance_formula]
  exact integral_mono_measure ht (ae_of_all _ fun _ => abs_nonneg _)
    ((L1.integrable_coeFn X).sub (L1.integrable_coeFn Y)).abs

omit [IsProbabilityMeasure P] in
lemma Represents.truncate (hf : Represents P u F) (hs : s ≤ T) :
    Represents P u (truncateAt s ∘ F) := by
  filter_upwards [hf] with w hw
  have ht := strip_smaller hs
  exact (hw.filter_mono (ae_mono ht)).trans
    (pack_coe ((L1.integrable_coeFn _).mono_measure ht)).symm

omit [IsProbabilityMeasure P] in
lemma Represents.unique (hf : Represents P u F) {G : Ω → Lone T}
    (hg : Represents P u G) : F =ᵐ[P] G := by
  filter_upwards [hf,hg] with w hw hx
  exact Lp.ext (hw.symm.trans hx)

def finiteView (T : ℝ) : SampleSpace → Lone T :=
  truncateAt T ∘ limitProjection ⌈T⌉₊

lemma finiteView_cont (T) : Continuous (finiteView T) :=
  (truncateAt_cont (Nat.le_ceil T)).comp (projection_cont _)

lemma finiteView_eq (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2) (μ T) (hd : 0 < d) :
    finiteView T ∘ sampling R μ d =ᵐ[P] sampleField R μ T d :=
  ((reading_sample R ha hd μ (⌈T⌉₊:ℕ)).represents.truncate (Nat.le_ceil T)).unique
    (reading_sample R ha hd μ T).represents

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.truncateAt_cont
#print axioms Manuscript.Mesh.Represents.truncate
#print axioms Manuscript.Mesh.Represents.unique
#print axioms Manuscript.Mesh.finiteView_cont
#print axioms Manuscript.Mesh.finiteView_eq

