import StableHeat.Integrals.Sides

/-! The right-limit extension of a rational skeleton with one-sided limits. -/
noncomputable section
namespace StableHeat.Paper
open Real Set MeasureTheory Filter Topology Function SPDE Poisson Joint Heat Cross
open scoped ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {ℱ : Filtration ℝ m}
  {a s t : ℝ} {X : Path Ω} {u : Density Ω} {N : Noise a P ℱ} {μ : State}
  {τ : ℕ → Ω → ℝ} {f : ℝ → ℝ} {I : ℝ → Ω → ℝ}

def rightValue (Z : ℝ → ℝ) (t : ℝ) := limUnder (right t) Z

namespace Sides
variable {Z : ℝ → ℝ} (H : Sides Z)
include H

lemma fromRight (ht : 0 ≤ t) : Tendsto Z (right t) (𝓝 (rightValue Z t)) := by
  have hr : ∀ᶠ r in right t, r ∈ rat ∩ Ioi t := self_mem_nhdsWithin
  exact tendsto_nhds_limUnder <| H (right t) t ht
    ⟨nhdsWithin_le_nhds,Or.inr (hr.mono fun _ h => h.2)⟩
    (hr.mono fun _ h => ⟨h.1,ht.trans (le_of_lt h.2)⟩)

lemma fromLeft (ht : 0 < t) : ∃ μ, Tendsto Z (left t) (𝓝 μ) := by
  have hr : ∀ᶠ r in left t, r ∈ rat ∩ Iio t := self_mem_nhdsWithin
  have he : left t ≤ 𝓝 t := nhdsWithin_le_nhds
  exact H (left t) t ht.le ⟨he,Or.inl (hr.mono fun _ h => h.2)⟩
    ((hr.and (he (le_mem_nhds ht))).mono fun _ h => ⟨h.1.1,h.2⟩)

lemma transfer {l : Filter ℝ} {S : Set ℝ} {x : ℝ} (hl : l ≤ 𝓝 t)
    (he : ∀ᶠ r in l, 0 ≤ r ∧ S ∈ right r) (hz : Tendsto Z (𝓝[S] t) (𝓝 x)) :
    Tendsto (fun r => rightValue Z (max r 0)) l (𝓝 x) := by
  refine tendsto_def.mpr fun A hA => ?_
  obtain ⟨B,hB,hc,hba⟩ := exists_mem_nhds_isClosed_subset hA
  obtain ⟨U,hU,hb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hz hB)
  filter_upwards [he,hl (eventually_eventually_nhds.mpr hU)] with r hr hr'
  change rightValue Z (max r 0) ∈ A
  rw [max_eq_left hr.1]
  exact hba <| hc.mem_of_tendsto (H.fromRight hr.1)
    (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hr') hr.2) hb)

lemma cadlag : IsCadlag (fun t => rightValue Z (max t 0)) := by
  constructor
  · intro t
    by_cases ht : 0 ≤ t
    · change Tendsto _ (𝓝[>] t) (𝓝 (rightValue Z (max t 0)))
      rw [max_eq_left ht]
      refine H.transfer (S := rat ∩ Ioi t) nhdsWithin_le_nhds ?_ (H.fromRight ht)
      filter_upwards [self_mem_nhdsWithin] with r hr
      refine ⟨ht.trans (le_of_lt hr),mem_of_superset self_mem_nhdsWithin fun y hy => ?_⟩
      exact ⟨hy.1,(show t < r from hr).trans (show r < y from hy.2)⟩
    · change Tendsto _ (𝓝[>] t) (𝓝 (rightValue Z (max t 0)))
      rw [max_eq_right (le_of_not_ge ht)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp ht))] with r hr
      rw [max_eq_right (le_of_lt hr)]
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨μ,hμ⟩ := H.fromLeft ht
      refine ⟨μ,H.transfer (S := rat ∩ Iio t) nhdsWithin_le_nhds ?_ hμ⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with r hr hr'
      refine ⟨hr',?_⟩
      exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))
    · refine ⟨rightValue Z 0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [max_eq_right ((le_of_lt hr).trans (not_lt.mp ht))]

end Sides
end StableHeat.Paper
