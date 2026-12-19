import StableHeat.Joint.Skeleton

/-! Càdlàg extension in the weak topology, tested against bounded continuous functions. -/
noncomputable section
namespace StableHeat.Joint
open Real Set MeasureTheory Filter Topology Poisson Cloud Loeb
open scoped ENNReal NNReal BoundedContinuousFunction
open SPDE Heat
variable {a s t r h ε C : ℝ} {μ ν : State} {d : ℕ → ℝ} {f g : ℝ → ℝ}


def extend (Z : ℝ → State) (t : ℝ) : State := (right t).limUnder Z
namespace Skeleton
variable {Z : ℝ → State} (H : Skeleton Z)
include H

lemma extended (ht : 0 ≤ t) : Tendsto Z (right t) (𝓝 (extend Z t)) :=
  tendsto_nhds_limUnder (H.right_limit ht)

lemma transfer {l : Filter ℝ} {S : Set ℝ} (hl : l ≤ 𝓝 t) (he : ∀ᶠ r in l, 0 ≤ r ∧ S ∈ right r)
    (hz : Tendsto Z (𝓝[S] t) (𝓝 μ)) :
    Tendsto (fun r => extend Z (max r 0)) l (𝓝 μ) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hu := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hz f
  refine tendsto_def.mpr fun A hA => ?_
  obtain ⟨B,hB,hc,hba⟩ := exists_mem_nhds_isClosed_subset hA
  obtain ⟨U,hU,hb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hu hB)
  filter_upwards [he,hl (eventually_eventually_nhds.mpr hU)] with r hr hr'
  change readTest f (extend Z (max r 0)) ∈ A
  rw [max_eq_left hr.1]
  apply hba
  refine hc.mem_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (H.extended hr.1) f) ?_
  exact mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hr') hr.2) hb

lemma cadlag : IsCadlag (fun t => extend Z (max t 0)) := by
  constructor
  · intro t
    by_cases ht : 0 ≤ t
    · change Tendsto _ (𝓝[>] t) (𝓝 (extend Z (max t 0)))
      rw [max_eq_left ht]
      refine H.transfer (S := rat ∩ Ioi t) nhdsWithin_le_nhds ?_ (H.extended ht)
      filter_upwards [self_mem_nhdsWithin] with r hr
      refine ⟨ht.trans (le_of_lt hr),mem_of_superset self_mem_nhdsWithin fun y hy => ?_⟩
      exact ⟨hy.1,(show t < r from hr).trans (show r < y from hy.2)⟩
    · change Tendsto _ (𝓝[>] t) (𝓝 (extend Z (max t 0)))
      rw [max_eq_right (le_of_not_ge ht)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (not_le.mp ht))] with r hr
      rw [max_eq_right (le_of_lt hr)]
  · intro t
    by_cases ht : 0 < t
    · obtain ⟨μ,hμ⟩ := H.left_limit ht
      refine ⟨μ,H.transfer (S := rat ∩ Iio t) nhdsWithin_le_nhds ?_ hμ⟩
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht)] with r hr hr'
      refine ⟨hr',?_⟩
      exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr))
    · refine ⟨extend Z 0,tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [max_eq_right ((le_of_lt hr).trans (not_lt.mp ht))]

end Skeleton

namespace Run
variable (R : Run a μ d)

def path (R : Run a μ d) : Path Space := fun t w => extend (fun r => R.X r w) t

lemma cadlag : ∀ᵐ w ∂dist a, IsCadlag (fun t => R.path (max t 0) w) :=
  R.skeleton.mono fun _ h => h.cadlag

end Run
end StableHeat.Joint
