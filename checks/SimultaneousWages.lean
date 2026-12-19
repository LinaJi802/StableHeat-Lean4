import checks.IncrementOfCharges

noncomputable section
namespace StableHeat.Cut.ShortDip
open Real Set MeasureTheory Filter Topology SPDE Levy Cloud Heat
open scoped ENNReal NNReal
open Growth hiding base
open Mix (grid grid_pos grid_le grid_anti)
open Growth.SourceStop (Bounded Endpoint)
open Growth.Sampling.Quadratic (Cutoff)
open ProbabilityTheory Function
variable {a d T t s h r x y z m b c k L C B β δ ε ξ : ℝ} {μ ν : State} {ω : World}
  {J i j n : ℕ} {A : Set World} {f g : ℝ → ℝ}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {ℱ : Filtration ℝ mΩ}
  {X Y : Path Ω} {U V : Density Ω} {D : ℝ → Ω → ℝ} {τ σ : World → ℝ} {E : Set Ω} {ρ : Ω → ℝ}
  {D₀ w₀ : ℕ → ℝ} {μ₀ ν₀ : ℕ → State} {p : Mark}
  {F G : World → Mark → ℝ}
local notation "p₀" => StableHeat.p

lemma right_grid (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (he : ∀ s ∈ Poisson.clockGrid T, f s = g s)
    (ht : t ∈ Icc (0:ℝ) T) : f t = g t := by
  rcases ht.2.eq_or_lt with h|h
  · exact he _ (Or.inl h)
  obtain ⟨q,hq,_,hl⟩ := Paper.short_sequence t
  have hm : Tendsto q atTop (𝓝[>] t) :=
    hl.mono_right (nhdsWithin_mono _ inter_subset_right)
  refine tendsto_nhds_unique_of_eventuallyEq ((hf t).tendsto.comp hm)
    ((hg t).tendsto.comp hm) ?_
  filter_upwards [hl.eventually self_mem_nhdsWithin,
    (hm.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds h)] with n hn hn'
  exact he _ (Or.inr ⟨hn.1,ht.1.trans (hq n),hn'.le⟩)
variable (H : Couple a d μ ν m)
local notation "Mₜ" => excess a d μ ν
local notation "P₀" => base a
local notation "Q₀" => biased a d μ ν m
include H

lemma aware_wage (c) : Aware a (wage a d μ ν 1 c) :=
  ((income_aware H.ha H.hd μ zero_le_one c).sub
    (income_aware H.ha H.hd ν zero_le_one c)).absolute

theorem wage_all (hc : 0 ≤ c) :
    ∀ᵐ w ∂P₀, ∀ t ∈ Icc (0:ℝ) 1, net a (wage a d μ ν 1 c) w t = c*Mₜ t w - c*m := by
  have he : ∀ᵐ w ∂P₀, ∀ t ∈ Poisson.clockGrid 1,
      net a (wage a d μ ν 1 c) w t = c*Mₜ (max t 0) w - c*m := by
    refine (ae_ball_iff (Poisson.grid_count _)).mpr fun t ht => ?_
    have hi := Poisson.grid_times zero_le_one ht
    filter_upwards [H.wage_increment hi.1 hc] with w hw
    rw [wage_net hi.2,max_eq_left hi.1,hw]
  filter_upwards [he,net_right (aware_wage H c),H.right] with w hw hn hr t ht
  have hg : IsRightContinuous (fun u => c*Mₜ (max u 0) w - c*m) :=
    fun u => (continuousWithinAt_const.mul (hr u)).sub continuousWithinAt_const
  simpa only [max_eq_left ht.1] using right_grid hn hg hw ht

theorem wage_stopped (R : Room a τ r) (hc : 0 ≤ c) :
    centered a (during τ (fun w => τ w+r) (wage a d μ ν 1 c)) =ᵐ[base a]
      fun w => c*changeAt a d μ ν τ r w := by
  filter_upwards [wage_all H hc,during_net (τ := τ) (σ := fun w => τ w+r)
    (aware_wage H c) (fun _ => le_add_of_nonneg_right R.length)] with w hw he
  rw [he,hw _ (R.last.mem w),hw _ (R.start.mem w),changeAt]
  ring

end StableHeat.Cut.ShortDip

#print axioms StableHeat.Cut.ShortDip.right_grid
#print axioms StableHeat.Cut.ShortDip.aware_wage
#print axioms StableHeat.Cut.ShortDip.wage_all
#print axioms StableHeat.Cut.ShortDip.wage_stopped

