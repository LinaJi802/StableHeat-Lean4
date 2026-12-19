import checks.AllAgesProduct
import Mathlib.Topology.EMetricSpace.BoundedVariation

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}


open ProbabilityTheory
variable {f g : ℝ → ℝ} {L R h : ℝ} {A : Set World}
  {D E : ℝ → ℝ} {S S' : Finset ℝ}

lemma variation_on_partition (h : Paced T R D S) (n : ℕ) (q : ℕ → ℝ)
    (hu : Monotone q) (hv : ∀ i ≤ n, q i ∈ Icc 0 T) :
    ∑ i ∈ Finset.range n, |D (q (i+1)) - D (q i)| ≤ R := by
  obtain ⟨_,_,A,ha,hh⟩ := h
  have hb := hv 0 (Nat.zero_le n)
  have hc := hv n le_rfl
  have hl := (abs_nonneg _).trans (hh 0 (q 0) le_rfl hb.1 hb.2).1
  have hr := (abs_nonneg _).trans (hh (q n) T hc.1 hc.2 le_rfl).1
  refine le_trans (Finset.sum_le_sum (g := fun i => A (q (i+1))-A (q i)) ?_) ?_
  · intro i hi
    have he := Finset.mem_range.mp hi
    exact (hh _ _ (hv i he.le).1 (hu (Nat.le_succ i)) (hv _ he).2).1
  rw [Finset.sum_range_sub (fun i => A (q i))]
  linarith only [ha,hl,hr]

theorem bounded_path_variation (h : Paced T R D S) :
    BoundedVariationOn D (Icc 0 T) := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := R)) ?_
  unfold eVariationOn
  refine iSup_le fun p => ?_
  obtain ⟨n,q,hu,hv⟩ := p
  simp only [edist_dist,Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (variation_on_partition h n q hu (fun i _ => hv i))

def OrthogonalToContinuous (D : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ E : ℝ → ℝ, ContinuousOn E (Icc 0 T) → ∀ ε : ℝ, 0 < ε →
    ∃ δ > 0, ∀ (n : ℕ) (q : ℕ → ℝ), Monotone q → (∀ i ≤ n, q i ∈ Icc 0 T) →
      (∀ i < n, q (i+1)-q i < δ) →
      (∑ i ∈ Finset.range n, |(D (q (i+1))-D (q i))*(E (q (i+1))-E (q i))|) < ε

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.variation_on_partition
#print axioms StableHeat.Cut.Concentration.bounded_path_variation

