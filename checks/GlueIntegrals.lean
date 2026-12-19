import checks.WindowProperties

noncomputable section
namespace Manuscript
open Real Set MeasureTheory ProbabilityTheory Function Filter Topology
open scoped ENNReal NNReal
universe u u'

namespace Mesh
open StableHeat Details
open SPDE Counting Joint Poisson
open scoped StableHeat.Restart.Space
set_option synthInstance.maxSize 1024

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  [IsProbabilityMeasure P] {a T t C : ℝ} {N : Noise a P ℱ} {μ : SPDE.State}
  {u : SPDE.Density Ω} {φ : ℝ → ℝ} {F : Poisson.Field Ω}
  {I J : ℝ → Ω → ℝ} {Z : ℕ → ℝ → Ω → ℝ} {w : Ω} {i j n k : ℕ}

def stitched (Z : ℕ → ℝ → Ω → ℝ) (t : ℝ) := Z ⌈t⌉₊ t

omit [IsProbabilityMeasure P] in
lemma restrict_integral (hi : IntegralOn N F T I) (ht : t ≤ T) :
    IntegralOn N F t I :=
  ⟨hi.cadlag,fun r hr => hi.fixed r ⟨hr.1,hr.2.trans ht⟩⟩

lemma integer_agreement (hz : ∀ n : ℕ, IntegralOn N F n (Z n)) (i j : ℕ) :
    ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) (min (i:ℝ) (j:ℝ)), Z i t w = Z j t w :=
  integral_on_unique (restrict_integral (hz i) (min_le_left _ _))
    (restrict_integral (hz j) (min_le_right _ _)) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))

lemma stitched_common (hz : ∀ n : ℕ, IntegralOn N F n (Z n)) :
    ∀ᵐ w ∂P, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) n, Z n t w = stitched Z t w := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (integer_agreement hz i))]
    with w hw i t ht
  exact hw i ⌈t⌉₊ t ⟨ht.1,le_min ht.2 (Nat.le_ceil t)⟩

theorem stitched_on (hz : ∀ n : ℕ, IntegralOn N F n (Z n)) (T) :
    IntegralOn N F T (stitched Z) := by
  constructor
  · filter_upwards [stitched_common hz,ae_all_iff.mpr (fun i => (hz i).cadlag)] with w hw hc
    apply Cut.cad_local
    intro t
    obtain ⟨i,hi⟩ := exists_nat_gt t
    refine ⟨_,hc i,?_⟩
    filter_upwards [gt_mem_nhds hi] with s hs
    exact hw i (max s 0) ⟨le_max_right _ _,max_le hs.le (Nat.cast_nonneg _)⟩
  · intro t ht
    exact (hz ⌈t⌉₊).fixed t ⟨ht.1,Nat.le_ceil _⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.restrict_integral
#print axioms Manuscript.Mesh.integer_agreement
#print axioms Manuscript.Mesh.stitched_common
#print axioms Manuscript.Mesh.stitched_on

