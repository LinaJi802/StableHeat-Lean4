import checks.UncappedVariation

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

variable {F G U V : ℝ → ℝ}

lemma shake_split (hx : ∀ t, U t = x + D t + F t) (s t : ℝ) :
    shake K U s t ≤ |D t - D s| + |F t - F s| := by
  refine (cap_lip ..).trans ?_
  rw [hx,hx,add_sub_add_comm,add_sub_add_left_eq_sub]
  exact abs_add_le ..

lemma cross_split (hx : ∀ t, U t = x + D t + F t) (hy : ∀ t, V t = y + E t + G t)
    (T K n) : crossSum T K U V n ≤
      (fullCross T D E n + fullCross T D G n) + (fullCross T F E n + fullCross T F G n) := by
  simp only [crossSum,fullCross,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  refine (mul_le_mul (shake_split hx _ _) (shake_split hy _ _) (shake_nn ..)
    (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  rw [add_mul,mul_add,mul_add]

lemma split_vanish (hx : ∀ t, U t = x + D t + F t) (hy : ∀ t, V t = y + E t + G t)
    (hD : Paced T R D ∅) (hE : Paced T L E ∅)
    (hF : Paced T C F S) (hG : Paced T B G S') (ht : 0 ≤ T) (hs : Disjoint S S') (K) :
    Tendsto (crossSum T K U V) atTop (𝓝 0) := by
  have h₁ := full_cross_zero hD hE ht (by simp)
  have h₂ := full_cross_zero hD hG ht (by simp)
  have h₃ := full_cross_zero hF hE ht (by simp)
  have h₄ := full_cross_zero hF hG ht hs
  have hh := (h₁.add h₂).add (h₃.add h₄)
  simp only [zero_add] at hh
  exact squeeze_zero (fun _ => cross_nn ..) (cross_split hx hy T K) hh

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.shake_split
#print axioms StableHeat.Cut.Concentration.cross_split
#print axioms StableHeat.Cut.Concentration.split_vanish

