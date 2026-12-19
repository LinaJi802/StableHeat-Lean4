import checks.JointAtPause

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

lemma strictly_inside (hr : 0 < r) (ho : Ordered u)
    (hh : insideBall x r u) (hp : 0 < net u) :
    deficit (lens r x) u < 0 := by
  have he : 3 * net u / 4 ≤ localTest (lens r x) u :=
    le_trans hh (center_test hr ho x)
  unfold deficit
  linarith only [hp,he]

lemma succeeds_positive (hx : succeeds H j x X) (ht : t ∈ Icc 0 (horizon j)) :
    0 < net (X t) :=
  lt_of_lt_of_le (mul_pos H.hz
    (rpow_pos_of_pos (add_pos_of_pos_of_nonneg (grid_pos j) ht.1) H.β)) (hx.1 t ht)

lemma short_horizon (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (ht : t ∈ Icc 0 (H.pause i)) :
    (s+t ∈ Icc 0 (horizon j) ∧ s+t ∈ Icc 0 (H.span i)) ∧
      (t ∈ Icc 0 (horizon j) ∧ t ∈ Icc 0 (H.span i)) := by
  have hp := H.duration i
  have hh := horizon_long hj
  have hspan : H.span i = 2*H.pause i := rfl
  obtain ⟨ht₁,ht₂⟩ := ht
  exact ⟨⟨⟨add_nonneg hs ht₁,by linarith only [hp.2,ht₂,hc,hh]⟩,
     ⟨add_nonneg hs ht₁,by linarith only [ht₂,hc,hspan]⟩⟩,
    ⟨⟨ht₁,by linarith only [ht₂,hp.2,hh]⟩,⟨ht₁,by linarith only [ht₁,ht₂,hspan]⟩⟩⟩

lemma necessary_before (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (ho : ∀ t, Ordered (evolve a d u t w)) (ho' : ∀ t, Ordered (evolve a d v t w))
    (hx : succeeds H j x X) (hx' : ∀ t ≥ 0, X (s+t) = evolve a d u t w)
    (hy : succeeds H j y Y) (hy' : ∀ t, Y t = evolve a d v t w)
    (ht : t ∈ Icc 0 (H.pause i)) :
    worse a d u v (lens (grid i) x) (lens (grid i) y) t w < 0 := by
  obtain ⟨⟨ht₁,ht₂⟩,ht₃,ht₄⟩ := short_horizon hs hc hj ht
  have hp := succeeds_positive hx ht₁
  have hb := hx.2.2 i _ ht₂
  rw [hx' _ ht.1] at hp hb
  have hy₁ := hy.2.2 i t ht₄
  have hy₂ := succeeds_positive hy ht₃
  rw [hy'] at hy₁ hy₂
  have h₁ := strictly_inside (grid_pos i) (ho t) hb hp
  have h₂ := strictly_inside (grid_pos i) (ho' t) hy₁ hy₂
  rw [worse, max_lt_iff]
  exact ⟨h₁,h₂⟩

lemma necessary_lower (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j)
    (ho : ∀ t, Ordered (evolve a d u t w))
    (hx : succeeds H j x X) (hx' : ∀ t ≥ 0, X (s+t) = evolve a d u t w) :
    3*H.level i/4 ≤ localTest (lens (grid i) x) (evolve a d u (H.pause i) w) := by
  have hp := (H.duration i).1.le
  obtain ⟨⟨ht₁,ht₂⟩,_⟩ := short_horizon hs hc hj (right_mem_Icc.mpr hp)
  have he := hx.1 _ ht₁
  have hb := hx.2.2 i _ ht₂
  rw [hx' _ hp] at he hb
  have hh : H.pause i ≤ grid j + (s+H.pause i) := by linarith only [hs,grid_pos j]
  have hn : H.level i ≤ net (evolve a d u (H.pause i) w) :=
    (mul_le_mul_of_nonneg_left (rpow_le_rpow hp hh H.hβ.le) H.hz.le).trans he
  have hl := le_trans (show 3 * net _ / 4 ≤ _ from hb) (center_test (grid_pos i) (ho _) x)
  linarith only [hn,hl]

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.strictly_inside
#print axioms StableHeat.Cut.Concentration.short_horizon
#print axioms StableHeat.Cut.Concentration.necessary_before
#print axioms StableHeat.Cut.Concentration.necessary_lower

