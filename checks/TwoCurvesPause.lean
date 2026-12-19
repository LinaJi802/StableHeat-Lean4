import checks.AfterBothMarks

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

lemma two_curves_lower (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (ho : ∀ t, Ordered (X t)) (hx : succeeds H j x X) :
    3*H.level i/4 ≤ localTest (lens (grid i) x) (X (s+H.pause i)) := by
  have hp := (H.duration i).1.le
  obtain ⟨⟨ht₁,ht₂⟩,_⟩ := short_horizon hs hc hj (right_mem_Icc.mpr hp)
  have hh : H.pause i ≤ grid j + (s+H.pause i) := by linarith only [hs,grid_pos j]
  have hn : H.level i ≤ net (X (s+H.pause i)) :=
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp hh H.hβ.le) H.hz.le).trans (hx.1 _ ht₁)
  have hl : 3*net (X (s+H.pause i))/4 ≤ localTest (lens (grid i) x) (X (s+H.pause i)) :=
    le_trans (hx.2.2 i _ ht₂) (center_test (grid_pos i) (ho _) x)
  linarith only [hn,hl]

theorem two_curves_pause (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (ho : ∀ t, Ordered (X t)) (ho' : ∀ t, Ordered (Y t))
    (hr : regularPair X) (hr' : regularPair Y)
    (hx : succeeds H j x X) (hy : succeeds H j y Y)
    (hx' : ∀ t ≥ 0, X (s+t) = evolve a d u t w)
    (hy' : ∀ t ≥ 0, Y t = evolve a d v t w) :
    w ∈ atPause a d u v (lens (grid i) x) (lens (grid i) y) (H.pause i) (H.level i) ∧
      H.z ≤ net (evolve a d v (horizon j) w) := by
  have hp := (H.duration i).1.le
  have hf := H.hl _ (grid_pos i) x
  have hg := H.hl _ (grid_pos i) y
  have h₁ := right_after (Y := walk a d u w) hr hs hx'
  have h₂ := right_after (Y := walk a d v w) hr' (le_refl (0:ℝ)) (fun t ht => by
    rw [zero_add];exact hy' t ht)
  have h₃ := fun t ht => two_curves_strict hs hc hj ho ho' hx hy hx' hy' (t := t) ht
  have he := alarm_later (worse_right hf hg h₁ h₂) hp (fun t ht => (h₃ t ht).le)
    (h₃ _ (right_mem_Icc.mpr hp))
  refine ⟨⟨he,?_,(pair_before hf hg h₁ h₂ hp he).2⟩,?_⟩
  · rw [← hx' _ hp]
    exact two_curves_lower hs hc hj ho hx
  rw [← hy' _ (horizon_mem _).1]
  exact succeeds_final hy

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.two_curves_lower
#print axioms StableHeat.Cut.Concentration.two_curves_pause

