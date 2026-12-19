import checks.ConditionalProductStep

noncomputable section
namespace StableHeat.Cut.Concentration
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open scoped ENNReal NNReal
variable {a d s t T r b x y m z C K B β δ ξ : ℝ} {μ ν : State} {w : World}
  {u v : States} {X Y : ℝ → States} {i j n : ℕ} {H : Target}

open Manuscript.Details (inf_lower inf_strict)
open ProbabilityTheory
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L h : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

lemma running_grid (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[flow a s] A) (n l : ℕ) :
    (∫ w in A, gridValue (discounted a d u v f g L K) (pairLimitTime a d u v f g K)
      s t n l w ∂base a) ≤
    (∫ w in A, discounted a d u v f g L K s w ∂base a) +
      ∑ j ∈ Finset.range l, ∫ w, errorAt a d u v f g K (knot s t n j) (knot s t n (j+1)) w
        ∂base a := by
  have hτ := limited_stops a d u v hf hg K
  have hi := discounted_int a d u v hf hg hk
  induction l with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero]
    exact le_rfl
  | succ l ih =>
    rw [grid_step ht hτ hi,Finset.sum_range_succ,← add_assoc]
    refine add_le_add ih ?_
    have hh := knot_le ht n l
    exact step_while_running ha hd hu hv hf hg hk (hs.trans hh)
      (knot_mono ht n (Nat.le_succ l))
      (((flow a).mono hh A hA).inter (running_read hτ _)) inter_subset_right

theorem running_estimate (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d)
    (hu : Ordered u) (hv : Ordered v) (hf : Mask f L) (hg : Mask g L)
    (h : ∀ y, f y*g y = 0)
    (hk : 0 ≤ K) (hs : 0 ≤ s) (ht : s ≤ t)
    (hA : MeasurableSet[flow a s] A) (hB : A ⊆ running (pairLimitTime a d u v f g K) s) :
    (∫ w in A, discounted a d u v f g L K (haltTime (pairLimitTime a d u v f g K) t w) w ∂base a) ≤
    ∫ w in A, discounted a d u v f g L K s w ∂base a := by
  have hτ := limited_stops a d u v hf hg K
  have he := grid_limit hs ht hτ ((flow a).le _ _ hA) hB
    (discounted_int a d u v hf hg hk) (discounted_bound a d u v f g hf.pos hk)
    (discounted_right ha hd u v hf hg K)
  have hx := (shifted_limit ha hd u v hf hg h hs ht hk).const_add
    (∫ w in A, discounted a d u v f g L K s w ∂base a)
  rw [add_zero] at hx
  refine le_of_tendsto_of_tendsto he hx (Eventually.of_forall fun n => ?_)
  refine (running_grid ha hd hu hv hf hg hk hs ht hA n (n+1)).trans_eq ?_
  congr 1
  exact (integral_finsetSum (Finset.range (n+1)) fun j _ => error_int a d u v
    hf.reg.bb hg.reg.bb hk (knot s t n j) (knot s t n (j+1))).symm

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.running_grid
#print axioms StableHeat.Cut.Concentration.running_estimate

