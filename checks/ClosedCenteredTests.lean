import checks.CenteredSubsequence

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Function
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}


variable {B : ℝ}


variable {J n : ℕ}
local notation "p₀" => StableHeat.p

variable {u : ℕ → State} {v w : ℕ → ℝ} {ι : ℕ → ℕ}

lemma undo_limit (h : Tendsto (fun i => recenter (v (ι i)) (u (ι i))) atTop (𝓝 μ))
    (hx : Tendsto (v ∘ ι) atTop (𝓝 x)) :
    Tendsto (u ∘ ι) atTop (𝓝 (recenter (-x) μ)) := by
  refine (recenter_lim h hx.neg).congr' ?_
  exact Eventually.of_forall fun i => undo_recenter _ _

lemma undo_pair (h : Tendsto
    (fun i => recenter (v (ι i)) (place (u (ι i)) (v (ι i)) (w (ι i))))
    atTop (𝓝 (place μ 0 m))) (hx : Tendsto (v ∘ ι) atTop (𝓝 x)) :
    Tendsto (fun i => place (u (ι i)) (v (ι i)) (w (ι i)))
      atTop (𝓝 (place (recenter (-x) μ) x m)) := by
  have he : recenter x (recenter (-x) μ) = μ := by
    simpa only [neg_neg] using undo_recenter (-x) μ
  have hg : recenter (-x) (place μ 0 m) = place (recenter (-x) μ) x m := by
    have eh := undo_recenter x (place (recenter (-x) μ) x m)
    rwa [recenter_place,he] at eh
  rw [← hg]
  exact undo_limit (u := fun i => place (u i) (v i) (w i)) h hx

lemma closed_centered_tests (hL : 0 ≤ L)
    (h : Tendsto (fun i => recenter (v (ι i)) (u (ι i))) atTop (𝓝 μ))
    (hl : ∀ n, ∀ i ≤ j, Mix.ledger a L (v n) i (u n) ≤ k*i+C) (x) :
    ∀ i ≤ j, Mix.ledger a L x i (recenter (-x) μ) ≤ k*i+C := by
  intro i hi
  have he : recenter x (recenter (-x) μ) = μ := by
    simpa only [neg_neg] using undo_recenter (-x) μ
  rw [← ledger_recenter a x hL,he]
  refine le_of_tendsto' (ledger_lim h (tendsto_const_nhds (x := 0)) a hL i) fun n => ?_
  rw [ledger_recenter a _ hL]
  exact hl _ _ hi

end StableHeat.Cut

#print axioms StableHeat.Cut.undo_limit
#print axioms StableHeat.Cut.undo_pair
#print axioms StableHeat.Cut.closed_centered_tests

