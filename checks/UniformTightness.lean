import checks.CompactMesh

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

lemma failure_sum (ε : ℝ) :
    HasSum (fun n : ℕ => ε * step (n+1+1)) (ε/2) := by
  have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
    (by norm_num)).mul_left (ε/4)
  convert! h using 1
  · ext n
    simp only [step,pow_succ]
    ring
  · ring

lemma failure_union (hε : 0 < ε) (A : ℕ → Set Ω)
    (h : ∀ n : ℕ, P.real (A n) ≤ ε * step (n+1+1)) :
    P.real (⋃ n, A n) ≤ ε/2 := by
  have he := failure_sum ε
  have hm : P (⋃ n, A n) ≤ ENNReal.ofReal (ε/2) := by
    rw [← he.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => (mul_pos hε (step_pos _)).le) he.summable]
    exact (measure_iUnion_le A).trans (tsum_le_tsum fun n => by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal (h n))
  simpa only [measureReal_def,ENNReal.toReal_ofReal (half_pos hε).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hm

lemma miss_compact {V : Ω → Lone T} {l : ℕ → ℕ} (hε : 0 < ε)
    (hs : P.real (sizeFailure V C) ≤ ε/2)
    (hg : ∀ k, P.real (gridFailure V (l k) k) ≤ ε * step (k+1)) :
    P.real {w | V w ∉ compactSet T C l} ≤ ε := by
  let A := fun n => gridFailure V (l (n+1)) (n+1)
  have ht : {w | V w ∉ compactSet T C l} ⊆ sizeFailure V C ∪ ⋃ n, A n := by
    intro w hw
    by_contra he
    apply hw
    refine ⟨show ‖V w‖ ≤ C from le_of_not_gt fun h => he (Or.inl h),mem_iInter.mpr fun n => ?_⟩
    change ‖V w - operator T (l (n+1)) 0 (V w)‖ ≤ step (n+1)
    exact le_of_not_gt fun h => he (Or.inr (mem_iUnion.mpr ⟨n,h⟩))
  exact (measureReal_mono ht).trans <| (measureReal_union_le _ _).trans <|
    (add_le_add hs (failure_union hε A (fun n => hg (n+1)))).trans_eq (add_halves ε)

theorem uniform_tight (R : Rain a P ℱ) (ha : a ∈ Ioo (1:ℝ) 2)
    (μ : SPDE.State) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ K : Set (Lone T), IsCompact K ∧
      ∀ d > 0, P.real {w | sampleField R μ T d w ∉ K} ≤ ε := by
  obtain ⟨C,_,l,h⟩ := mesh_probabilities R ha μ hT hε
  exact ⟨_,compactSet_compact T C l,fun d hd =>
    miss_compact hε (h d hd).1 (h d hd).2⟩

end Mesh

end Manuscript

#print axioms Manuscript.Mesh.failure_sum
#print axioms Manuscript.Mesh.failure_union
#print axioms Manuscript.Mesh.miss_compact
#print axioms Manuscript.Mesh.uniform_tight

