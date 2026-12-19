import checks.MaskIncrements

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

lemma quiet_before {S : Finset ℝ} (h : t ∉ S) :
    ∀ᶠ v in 𝓝[<] t, ∀ r ∈ S, r ∉ Ioc v t := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro r hr
  by_cases he : r ≤ t
  · have ht : r < t := he.lt_of_ne (by rintro rfl;exact h hr)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with v hv hh
    exact not_lt_of_ge (le_of_lt hv) hh.1
  exact .of_forall fun _ hh => he hh.2

lemma continuous_off (h : Paced T R D S) (ht : t ∈ Ioc 0 T) (he : t ∉ S) :
    ContinuousWithinAt D (Iio t) t := by
  obtain ⟨C,_,_,_,hc⟩ := h
  have hl : Tendsto (fun v => C*(t-v)) (𝓝[<] t) (𝓝 0) := by
    simpa only [sub_self,mul_zero] using
      ((tendsto_const_nhds (x := t)).sub
        (show Tendsto (fun x : ℝ => x) (𝓝[<] t) (𝓝 t) from nhdsWithin_le_nhds)).const_mul C
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1),
    self_mem_nhdsWithin,quiet_before he] with v hv hu hq
  rw [dist_comm,Real.dist_eq]
  exact (hc v t (le_of_lt hv) (le_of_lt hu) ht.2).2 hq

lemma no_joint_jump (hd : Paced T R D S) (he : Paced T L E S') (hs : Disjoint S S')
    (ht : t ∈ Ioc 0 T) :
    ContinuousWithinAt D (Iio t) t ∨ ContinuousWithinAt E (Iio t) t := by
  by_cases h : t ∈ S
  · exact Or.inr (continuous_off he ht (Finset.disjoint_left.mp hs h))
  exact Or.inl (continuous_off hd ht h)

lemma paced_flat (T c : ℝ) : Paced T 0 (fun _ => c) ∅ :=
  ⟨0,le_rfl,fun _ => 0,by simp,fun _ _ _ _ _ => by simp⟩

lemma paced_lipschitz (hC : 0 ≤ C)
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → |D t - D s| ≤ C*(t-s)) :
    Paced T (C*T) D ∅ := by
  refine ⟨C,hC,fun r => C*r,by simp,fun s t hs ht hu => ?_⟩
  have hh := h s t hs ht hu
  exact ⟨hh.trans_eq (mul_sub C t s),fun _ => hh⟩

end StableHeat.Cut.Concentration

#print axioms StableHeat.Cut.Concentration.quiet_before
#print axioms StableHeat.Cut.Concentration.continuous_off
#print axioms StableHeat.Cut.Concentration.no_joint_jump
#print axioms StableHeat.Cut.Concentration.paced_flat
#print axioms StableHeat.Cut.Concentration.paced_lipschitz

