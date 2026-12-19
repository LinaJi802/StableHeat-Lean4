import checks.UniformCutoffsEverywhere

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

def readsWindow (μ : SPDE.State) (u : SPDE.Density Ω) (J : ℝ → Ω → ℝ)
    (Z : ℕ → ℝ → Ω → ℝ) (w : Ω) (t : ℝ) :=
  SPDE.Slice (u t w) ∧ SPDE.total (u t w) = SPDE.mass μ + J t w ∧
    ∀ k, SPDE.pair (u t w) (window k) = rhsAt μ u (window k) (Z k) t w

omit [IsProbabilityMeasure P] in
lemma FullField.reads_windows (h : FullField N μ u)
    (hz : ∀ k n : ℕ, fieldEquation N μ n u (window k) (Z k)) {κ : ℕ → ℕ}
    (hk : StrictMono κ) (hu : ∀ᵐ w ∂P, ∀ T : ℝ, windowControl μ u J Z κ w T) :
    ∀ᵐ w ∂P, ∀ᵐ t ∂volume, 0 < t → readsWindow μ u J Z w t := by
  have hi (n : ℕ) :
      ∀ᵐ w ∂P, ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) n → readsWindow μ u J Z w t := by
    filter_upwards [hu,(h n).slices,(h n).common_response (fun k => hz k n)] with w hw hs hr
    obtain ⟨e,he,hb⟩ := hw n
    refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
    filter_upwards [hs,hr,ae_restrict_mem measurableSet_Ioc] with t ht hq htn
    have heq (k) := (hq k).trans (rhsAt_eq _ _ _ _ htn.2 w)
    refine ⟨ht,total_on_slice ht hk he ?_,heq⟩
    intro k
    rw [heq]
    exact hb k t (Ioc_subset_Icc_self htn)
  filter_upwards [ae_all_iff.mpr hi] with w hw
  filter_upwards [ae_all_iff.mpr hw] with t ht hp
  exact ht ⌈t⌉₊ ⟨hp,Nat.le_ceil _⟩

omit m in
theorem readsWindow.tails (h : readsWindow μ u J Z w t) (k : ℕ) :
    let b := SPDE.mass μ + J t w - rhsAt μ u (window k) (Z k) t w
    (∫ x in (support (window k))ᶜ, u t w x) ≤ b ∧
    ((snapshot (u t w)) : Measure ℝ).real (tsupport (window k))ᶜ ≤ b := by
  dsimp only
  rw [← h.2.1,← h.2.2]
  exact ⟨outside_support h.1 k,outside_closed h.1 k⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.FullField.reads_windows
#print axioms Manuscript.Mesh.readsWindow.tails

