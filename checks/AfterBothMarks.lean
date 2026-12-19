import checks.SuccessAtPause
import checks.PairCharge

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
variable {D : ℝ → World → ℝ} {f g : ℝ → ℝ} {L : ℝ} {A : Set World}
  {τ σ : World → WithTop ℝ} {l : ℕ}

lemma right_after (hr : regularPair X) (hs : 0 ≤ s)
    (h : ∀ t, 0 ≤ t → X (s+t) = Y t) : regularPair Y := by
  intro t
  rcases le_or_gt 0 t with ht|ht
  · have he (r) (hr' : 0 ≤ r) : Y (max r 0) = X (max (s+r) 0) := by
      rw [max_eq_left hr',max_eq_left (add_nonneg hs hr')]
      exact (h r hr').symm
    refine ((hr (s+t)).comp (f := fun r => s+r)
      (continuous_const.add continuous_id').continuousWithinAt
        (fun r h' => add_lt_add_right (show t < r from h') s)).congr ?_ ?_
    · exact fun r h' => he r (ht.trans (le_of_lt h'))
    exact he _ ht
  refine (continuousWithinAt_const (b := Y 0)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with r h'
    rw [max_eq_right (le_of_lt h')]
  rw [max_eq_right ht.le]

lemma two_curves_strict (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (ho : ∀ t, Ordered (X t)) (ho' : ∀ t, Ordered (Y t))
    (hx : succeeds H j x X) (hy : succeeds H j y Y)
    (hx' : ∀ t ≥ 0, X (s+t) = evolve a d u t w)
    (hy' : ∀ t ≥ 0, Y t = evolve a d v t w)
    (ht : t ∈ Icc 0 (H.pause i)) :
    worse a d u v (lens (grid i) x) (lens (grid i) y) t w < 0 := by
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := short_horizon hs hc hj ht
  rw [worse,← hx' t ht.1,← hy' t ht.1]
  exact max_lt (strictly_inside (grid_pos i) (ho _) (hx.2.2 i _ ht₂) (succeeds_positive hx ht₁))
    (strictly_inside (grid_pos i) (ho' _) (hy.2.2 i _ ht₄) (succeeds_positive hy ht₃))

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.right_after
#print axioms StableHeat.Cut.Concentration.two_curves_strict

