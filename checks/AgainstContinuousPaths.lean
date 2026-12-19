import checks.PathVariation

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

theorem zero_with_continuous (h : Paced T R D S) : OrthogonalToContinuous D T := by
  intro E he ε hε
  have hx : 0 < |R|+1 := by positivity
  have hc := div_pos hε hx
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous he) _ hc
  refine ⟨δ,hδ,fun n q hu hv hq => ?_⟩
  have h₁ := variation_on_partition h n q hu hv
  refine lt_of_le_of_lt ?_ (show R * (ε/(|R|+1)) < ε from ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hc.le)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hq' : dist (q (i+1)) (q i) < δ := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]
      exact hq i hi'
    rw [abs_mul,← Real.dist_eq (E _) (E _)]
    exact mul_le_mul_of_nonneg_left (hclose _ (hv _ hi') _ (hv i hi'.le) hq').le (abs_nonneg _)
  have hr := (le_abs_self R).trans_lt (lt_add_one |R|)
  exact (mul_lt_mul_of_pos_right hr hc).trans_eq (mul_div_cancel₀ ε hx.ne')

lemma paced_distance (h : Paced T R D ∅) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, dist (D t) (D s) ≤ C*dist t s := by
  obtain ⟨C,hC,_,_,hd⟩ := h
  refine ⟨C,hC,fun s hs t ht => ?_⟩
  rcases le_total s t with h|h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hd s t hs.1 h ht.2).2 (by simp)
  rw [dist_comm (D t),dist_comm t,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (hd t s ht.1 h hs.2).2 (by simp)

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.zero_with_continuous
#print axioms StableHeat.Cut.Concentration.paced_distance

