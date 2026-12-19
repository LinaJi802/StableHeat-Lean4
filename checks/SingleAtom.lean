import checks.ExcessDrift

noncomputable section
namespace StableHeat.Cut
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal
variable {a d T t s : ℝ} {μ ν : State} {ω : World} {p : Mark} {f g : ℝ → ℝ}

variable {h r x y z : ℝ} {ϖ : World} {V W : Values}

open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
variable {m b c k L C β ξ ε : ℝ} {j i : ℕ} {A : Set World}



lemma Good.mass_changes (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (t : ℝ) :
    mass (state a d μ t ω) - mass (state a d μ t (wipe t ω)) =
      ∑ p ∈ h.points t, if p.1 < t then 0 else size a d μ ω p := by
  rw [h.expansion ha hd (le_refl t),h.left_expansion ha hd,← eval_one,← eval_one,
    eval_plus _ _ (BB.const 1),eval_plus _ _ (BB.const 1),add_sub_add_left_eq_sub,
    sum_test _ _ (BB.const 1),sum_test _ _ (BB.const 1),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold leftSource
  split
  · exact sub_self _
  rename_i hn
  have he := le_antisymm (h.supported hp).2 (le_of_not_gt hn)
  rw [eval_zero_state,sub_zero,shot_mass,he,ite_eq_left le_rfl,sub_self,fade_zero,mul_one]

lemma Good.single_atom (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (hp : N ω {p} ≠ 0) :
    mass (state a d μ p.1 ω) - mass (state a d μ p.1 (wipe p.1 ω)) = size a d μ ω p := by
  have h₀ := h.atPoint hp
  rw [h.mass_changes ha hd,Finset.sum_eq_single p]
  · exact ite_eq_right (lt_irrefl p.1)
  · intro q hq hn
    exact ite_eq_left (lt_of_le_of_ne (h.supported hq).2 (fun he => hn
      (Selection.distinct_time h₀.2.1.1 (h.mem.mp hq).2 h₀.2.1.2 he.symm).symm))
  intro hn
  rw [ite_eq_right (lt_irrefl p.1)]
  exact le_antisymm (le_of_not_gt (mt (h.points_iff ha hd le_rfl hp).mpr hn)) (size_nn ..)

open Function in
lemma Good.mass_left (h : Good a d μ ω) (ha : 0 < a) (hd : 0 ≤ d) (ht : 0 < t) :
    Tendsto (fun s => mass (state a d μ s ω)) (𝓝[<] t) (𝓝 (mass (state a d μ t (wipe t ω)))) := by
  rw [h.wipe_left ha hd ht]
  refine (mass_cont.continuousAt.tendsto.comp
    ((h.cadlag ha hd).tendsto_nhdsLT_leftLim t)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with r hr
  rw [comp_apply,max_eq_left (le_of_lt hr)]

end StableHeat.Cut

#print axioms StableHeat.Cut.Good.mass_changes
#print axioms StableHeat.Cut.Good.single_atom
#print axioms StableHeat.Cut.Good.mass_left

