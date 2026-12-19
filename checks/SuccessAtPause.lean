import checks.ThreeQuarters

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

lemma succeeds_final (hy : succeeds H j y Y) : H.z ≤ net (Y (horizon j)) := by
  have hi := hy.1 _ (right_mem_Icc.mpr (horizon_mem j).1)
  rwa [show grid j + horizon j = 1 by unfold horizon;ring,one_rpow,mul_one] at hi

lemma short_necessary (ha : a ∈ Ioo (1:ℝ) 2) (hd : 0 < d) (hu : Ordered u) (hv : Ordered v)
    (hs : 0 ≤ s) (hc : s < H.pause i) (hj : 1 ≤ j) (x y) :
    ∀ᵐ w ∂base a, w ∈ simultaneous H j a d x y s u v →
    w ∈ atPause a d u v (lens (grid i) x) (lens (grid i) y) (H.pause i) (H.level i) ∧
      H.z ≤ net (evolve a d v (horizon j) w) := by
  have hp := (H.duration i).1.le
  have h₀ := (short_horizon hs hc hj (left_mem_Icc.mpr hp)).1.1.2
  rw [add_zero] at h₀
  have hf := H.hl _ (grid_pos i) x
  have hg := H.hl _ (grid_pos i) y
  filter_upwards [hu.evolves ha hd,hv.evolves ha hd,walk_regular ha hd u,walk_regular ha hd v]
    with w ho ho' hu' hv' hw
  obtain ⟨⟨X,hx,_,hr⟩,hy⟩ := hw
  have hh := hr h₀
  have hV (t) : walk a d v w t = evolve a d v t w := rfl
  have hn := fun t ht => necessary_before hs hc hj ho ho' hx hh hy hV (t := t) ht
  have he := alarm_later (worse_right hf hg hu' hv') hp (fun t ht => (hn t ht).le)
    (hn _ (right_mem_Icc.mpr hp))
  have hj' := succeeds_final hy
  rw [hV] at hj'
  exact ⟨⟨he,necessary_lower hs hc hj ho hx hh,(pair_before hf hg hu' hv' hp he).2⟩,hj'⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.succeeds_final
#print axioms StableHeat.Cut.Concentration.short_necessary

